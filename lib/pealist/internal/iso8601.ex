defmodule Pealist.Internal.Iso8601 do
  @moduledoc """
  Proleptic Gregorian calendar arithmetic (Howard Hinnant's exact Euclidean formula)
  and Apple XML `<date>` ISO-8601 UTC formatting/parsing.
  """

  alias Pealist.Date, as: PDate

  @apple_epoch_offset_seconds 978_307_200
  # Apple-epoch seconds for 0001-01-01T00:00:00Z .. 9999-12-31T23:59:59Z
  @min_iso_apple_seconds -63_113_904_000
  @max_iso_apple_seconds 252_423_993_599

  @doc """
  Euclidean floor division (`ediv`) for integer `a` and positive divisor `d > 0`.
  """
  @spec ediv(integer(), pos_integer()) :: integer()
  def ediv(a, d) when is_integer(a) and is_integer(d) and d > 0 do
    q = div(a, d)
    r = rem(a, d)
    if r < 0, do: q - 1, else: q
  end

  @doc """
  Returns `true` if `year` is a proleptic Gregorian leap year.
  """
  @spec leap_year?(integer()) :: boolean()
  def leap_year?(year) when is_integer(year) do
    (rem(year, 4) === 0 and rem(year, 100) !== 0) or rem(year, 400) === 0
  end

  @doc """
  Number of days in Gregorian `(year, month)` for `month` in `1..12`.
  """
  @spec days_in_month(integer(), integer()) :: non_neg_integer()
  def days_in_month(_year, month) when month in [1, 3, 5, 7, 8, 10, 12], do: 31
  def days_in_month(_year, month) when month in [4, 6, 9, 11], do: 30
  def days_in_month(year, 2), do: if(leap_year?(year), do: 29, else: 28)
  def days_in_month(_year, _month), do: 0

  @doc """
  Days since Unix epoch (`1970-01-01`) from proleptic Gregorian `(year, month, day)`.
  """
  @spec days_from_civil(integer(), 1..12, 1..31) :: integer()
  def days_from_civil(y, m, d) when is_integer(y) and is_integer(m) and is_integer(d) do
    y1 = if m <= 2, do: y - 1, else: y
    era = ediv(y1, 400)
    yoe = y1 - era * 400
    m1 = if m > 2, do: m - 3, else: m + 9
    doy = div(153 * m1 + 2, 5) + d - 1
    doe = yoe * 365 + div(yoe, 4) - div(yoe, 100) + doy
    era * 146_097 + doe - 719_468
  end

  @doc """
  Proleptic Gregorian `{year, month, day}` from days since Unix epoch (`1970-01-01`).
  """
  @spec civil_from_days(integer()) :: {integer(), 1..12, 1..31}
  def civil_from_days(z) when is_integer(z) do
    z1 = z + 719_468
    era = ediv(z1, 146_097)
    doe = z1 - era * 146_097
    yoe = div(doe - div(doe, 1460) + div(doe, 36_524) - div(doe, 146_096), 365)
    y = yoe + era * 400
    doy = doe - (365 * yoe + div(yoe, 4) - div(yoe, 100))
    mp = div(5 * doy + 2, 153)
    d = doy - div(153 * mp + 2, 5) + 1
    m = if mp < 10, do: mp + 3, else: mp - 9
    y_final = if m <= 2, do: y + 1, else: y
    {y_final, m, d}
  end

  @doc """
  Formats a `%Pealist.Date{}` as Apple's canonical XML timestamp `YYYY-MM-DDTHH:MM:SSZ`.
  """
  @spec format(PDate.t()) :: {:ok, String.t()} | {:error, {:invalid_date, term(), String.t()}}
  def format(%PDate{seconds_since_2001: secs}) when secs in [:nan, :infinity, :neg_infinity] do
    {:error, {:invalid_date, secs, "date timestamp is NaN or infinite"}}
  end

  def format(%PDate{seconds_since_2001: secs}) when not is_float(secs) do
    {:error, {:invalid_date, secs, "invalid date timestamp"}}
  end

  def format(%PDate{seconds_since_2001: secs}) do
    whole_apple = round_half_away(secs)

    if whole_apple < @min_iso_apple_seconds or whole_apple > @max_iso_apple_seconds do
      {:error, {:invalid_date, secs, "date out of supported ISO-8601 range (0001..9999)"}}
    else
      unix_secs = whole_apple + @apple_epoch_offset_seconds
      days = ediv(unix_secs, 86_400)
      sec_of_day = unix_secs - days * 86_400
      hour = div(sec_of_day, 3600)
      minute = div(rem(sec_of_day, 3600), 60)
      second = rem(sec_of_day, 60)
      {year, month, day} = civil_from_days(days)

      {:ok,
       pad_year(year) <>
         "-" <>
         pad2(month) <>
         "-" <>
         pad2(day) <>
         "T" <>
         pad2(hour) <>
         ":" <>
         pad2(minute) <>
         ":" <>
         pad2(second) <>
         "Z"}
    end
  end

  defp round_half_away(secs) when secs >= 0.0, do: trunc(:math.floor(secs + 0.5))
  defp round_half_away(secs), do: -trunc(:math.floor(-secs + 0.5))

  defp pad2(n) when n >= 0 and n < 10, do: "0" <> Integer.to_string(n)
  defp pad2(n), do: Integer.to_string(n)

  defp pad_year(y) when y < 0, do: "-" <> pad4(-y)
  defp pad_year(y), do: pad4(y)

  defp pad4(n) when n < 10, do: "000" <> Integer.to_string(n)
  defp pad4(n) when n < 100, do: "00" <> Integer.to_string(n)
  defp pad4(n) when n < 1000, do: "0" <> Integer.to_string(n)
  defp pad4(n), do: Integer.to_string(n)

  @doc """
  Parses an ISO-8601 UTC timestamp `YYYY-MM-DDTHH:MM:SS[.fff]Z` into `%Pealist.Date{}`.
  """
  @spec parse(String.t(), non_neg_integer()) ::
          {:ok, PDate.t()} | {:error, {:invalid_date, non_neg_integer(), String.t()}}
  def parse(input, offset \\ 0) when is_binary(input) do
    trimmed = trim_leading_ws(input)
    {neg_year, rest0} = strip_year_sign(trimmed)

    case parse_iso_components(rest0) do
      {:ok, year_nat, month, day, time} ->
        year = if neg_year, do: -year_nat, else: year_nat
        build_parsed_date(year, month, day, time, offset)

      :error ->
        {:error, {:invalid_date, offset, "invalid ISO-8601 UTC date"}}
    end
  end

  defp parse_iso_components(rest0) do
    with {:ok, year_nat, r1} <- parse_n_digits_sep(rest0, 4, ?-),
         {:ok, month, r2} <- parse_n_digits_sep(r1, 2, ?-),
         {:ok, day, r3} <- parse_n_digits_t(r2, 2),
         {:ok, hour, r4} <- parse_n_digits_sep(r3, 2, ?:),
         {:ok, minute, r5} <- parse_n_digits_sep(r4, 2, ?:),
         {:ok, second, r6} <- parse_n_digits(r5, 2),
         {:ok, frac} <- parse_optional_fraction_z(r6) do
      {:ok, year_nat, month, day, {hour, minute, second, frac}}
    end
  end

  defp parse_n_digits_sep(bin, count, sep) do
    case parse_n_digits(bin, count) do
      {:ok, val, <<^sep::8, rest::binary>>} -> {:ok, val, rest}
      _ -> :error
    end
  end

  defp parse_n_digits_t(bin, count) do
    case parse_n_digits(bin, count) do
      {:ok, val, <<sep::8, rest::binary>>} when sep in [?T, ?t] -> {:ok, val, rest}
      _ -> :error
    end
  end

  defp parse_optional_fraction_z(bin) do
    case parse_optional_fraction(bin) do
      {:ok, frac, <<z::8, tail::binary>>} when z in [?Z, ?z] ->
        if ws_only?(tail), do: {:ok, frac}, else: :error

      _ ->
        :error
    end
  end

  defp trim_leading_ws(<<b::8, rest::binary>>) when b in [32, 9, 10, 13],
    do: trim_leading_ws(rest)

  defp trim_leading_ws(rest), do: rest

  defp ws_only?(<<>>), do: true
  defp ws_only?(<<b::8, rest::binary>>) when b in [32, 9, 10, 13], do: ws_only?(rest)
  defp ws_only?(_), do: false

  defp strip_year_sign(<<"-", rest::binary>>), do: {true, rest}
  defp strip_year_sign(rest), do: {false, rest}

  defp build_parsed_date(_year, month, _day, _time, offset) when month < 1 or month > 12 do
    {:error,
     {:invalid_date, offset, "month " <> Integer.to_string(month) <> " out of range 1..12"}}
  end

  defp build_parsed_date(year, month, day, {hour, minute, second, frac}, offset) do
    max_day = days_in_month(year, month)

    cond do
      day < 1 or day > max_day ->
        {:error,
         {:invalid_date, offset,
          "day " <> Integer.to_string(day) <> " out of range 1.." <> Integer.to_string(max_day)}}

      hour > 23 or minute > 59 or second > 59 ->
        {:error, {:invalid_date, offset, "time out of range"}}

      true ->
        days = days_from_civil(year, month, day)
        unix_secs = days * 86_400 + hour * 3600 + minute * 60 + second
        apple_secs = unix_secs - @apple_epoch_offset_seconds
        {:ok, %PDate{seconds_since_2001: apple_secs * 1.0 + frac}}
    end
  end

  defp parse_n_digits(bin, count), do: parse_n_digits(bin, count, 0)
  defp parse_n_digits(rest, 0, acc), do: {:ok, acc, rest}

  defp parse_n_digits(<<d::8, rest::binary>>, count, acc) when d >= ?0 and d <= ?9 do
    parse_n_digits(rest, count - 1, acc * 10 + (d - ?0))
  end

  defp parse_n_digits(_bin, _count, _acc), do: :error

  defp parse_optional_fraction(<<".", rest::binary>>),
    do: parse_frac_digits(rest, 0, 1.0, 0, false)

  defp parse_optional_fraction(other), do: {:ok, 0.0, other}

  defp parse_frac_digits(<<d::8, rest::binary>>, num, scale, count, _seen)
       when d >= ?0 and d <= ?9 do
    if count < 18 do
      parse_frac_digits(rest, num * 10 + (d - ?0), scale * 10.0, count + 1, true)
    else
      parse_frac_digits(rest, num, scale, count, true)
    end
  end

  defp parse_frac_digits(rest, num, scale, _count, true), do: {:ok, num / scale, rest}
  defp parse_frac_digits(_rest, _num, _scale, _count, false), do: :error
end
