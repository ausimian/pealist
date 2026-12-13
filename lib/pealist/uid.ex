defmodule Pealist.Uid do
  @moduledoc """
  CoreFoundation `CF$UID` reference value (used by `NSKeyedArchiver` in `bplist00`
  and encoded as `<dict><key>CF$UID</key><integer>N</integer></dict>` in XML).
  """

  @enforce_keys [:value]
  defstruct [:value]

  @type t :: %__MODULE__{value: non_neg_integer()}

  @spec new(non_neg_integer()) :: t()
  def new(value) when is_integer(value) and value >= 0, do: %__MODULE__{value: value}
end
