defmodule Pealist.Real do
  @moduledoc """
  BEAM-safe representation for IEEE-754 special floating-point values (`:nan`,
  `:infinity`, `:neg_infinity`) as well as finite floats.

  Ordinary finite floats can be passed directly as `float()` anywhere a plist
  real is accepted; `%Pealist.Real{}` is returned on decode for non-finite values
  (`NaN`, `+Inf`, `-Inf`) that BEAM native floats cannot represent.
  """

  @enforce_keys [:value]
  defstruct [:value]

  @type value :: float() | :infinity | :neg_infinity | :nan
  @type t :: %__MODULE__{value: value()}

  @spec nan() :: t()
  def nan, do: %__MODULE__{value: :nan}

  @spec infinity() :: t()
  def infinity, do: %__MODULE__{value: :infinity}

  @spec neg_infinity() :: t()
  def neg_infinity, do: %__MODULE__{value: :neg_infinity}

  @spec finite(float()) :: t()
  def finite(f) when is_float(f), do: %__MODULE__{value: f}
end
