defmodule Pealist.Date do
  @moduledoc """
  Apple CoreFoundation timestamp (`CFAbsoluteTime`): seconds since `2001-01-01T00:00:00Z`.
  """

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

  @spec from_datetime(DateTime.t()) :: t()
  def from_datetime(%DateTime{} = dt) do
    unix = DateTime.to_unix(dt, :microsecond) / 1_000_000.0
    of_unix_seconds(unix)
  end

  @spec to_datetime(t()) :: {:ok, DateTime.t()} | {:error, atom()}
  def to_datetime(%__MODULE__{seconds_since_2001: secs}) when is_float(secs) do
    unix_us = round((secs + @apple_epoch_offset_seconds) * 1_000_000)
    DateTime.from_unix(unix_us, :microsecond)
  end

  def to_datetime(%__MODULE__{}), do: {:error, :non_finite_date}
end
