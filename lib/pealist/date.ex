defmodule Pealist.Date do
  @moduledoc """
  Apple CoreFoundation timestamp (`CFAbsoluteTime`): seconds since `2001-01-01T00:00:00Z`.
  """

  alias Pealist.Internal.Iso8601

  @apple_epoch_offset_seconds 978_307_200

  @enforce_keys [:seconds_since_2001]
  defstruct [:seconds_since_2001]

  @type seconds :: float() | :infinity | :neg_infinity | :nan
  @type t :: %__MODULE__{seconds_since_2001: seconds()}

  @spec apple_epoch_offset_seconds() :: integer()
  def apple_epoch_offset_seconds, do: @apple_epoch_offset_seconds

  @spec of_apple_seconds(integer() | float()) :: t()
  def of_apple_seconds(secs) when is_integer(secs),
    do: %__MODULE__{seconds_since_2001: secs * 1.0}

  def of_apple_seconds(secs) when is_float(secs),
    do: %__MODULE__{seconds_since_2001: secs}

  @spec of_unix_seconds(integer() | float()) :: t()
  def of_unix_seconds(secs) when is_number(secs),
    do: %__MODULE__{seconds_since_2001: secs * 1.0 - @apple_epoch_offset_seconds * 1.0}

  @spec to_unix_seconds(t()) :: float() | :infinity | :neg_infinity | :nan
  def to_unix_seconds(%__MODULE__{seconds_since_2001: secs}) when is_float(secs),
    do: secs + @apple_epoch_offset_seconds * 1.0

  def to_unix_seconds(%__MODULE__{seconds_since_2001: special}), do: special

  @doc """
  Converts a `Calendar.ISO` `DateTime` into a `%Pealist.Date{}` timestamp.

  Raises `ArgumentError` if `dt` uses a calendar other than `Calendar.ISO`
  (convert with `DateTime.convert!(dt, Calendar.ISO)` first).
  """
  @spec from_datetime(DateTime.t()) :: t()
  def from_datetime(%DateTime{
        calendar: Calendar.ISO,
        year: year,
        month: month,
        day: day,
        hour: hour,
        minute: minute,
        second: second,
        microsecond: {us, _precision},
        utc_offset: utc_offset,
        std_offset: std_offset
      }) do
    days = Iso8601.days_from_civil(year, month, day)
    unix_secs = days * 86_400 + hour * 3600 + minute * 60 + second - utc_offset - std_offset
    apple_secs = unix_secs - @apple_epoch_offset_seconds
    %__MODULE__{seconds_since_2001: apple_secs * 1.0 + us / 1_000_000.0}
  end

  def from_datetime(%DateTime{}) do
    :erlang.error(%ArgumentError{
      message:
        "Pealist.Date.from_datetime/1 only supports Calendar.ISO DateTime structs; convert with DateTime.convert!(dt, Calendar.ISO) first"
    })
  end

  @spec to_datetime(t()) :: {:ok, DateTime.t()} | {:error, atom()}
  def to_datetime(%__MODULE__{seconds_since_2001: secs}) when is_float(secs) do
    unix_us = round((secs + @apple_epoch_offset_seconds) * 1_000_000)
    DateTime.from_unix(unix_us, :microsecond)
  end

  def to_datetime(%__MODULE__{}), do: {:error, :non_finite_date}
end
