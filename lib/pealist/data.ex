defmodule Pealist.Data do
  @moduledoc """
  Explicit wrapper for raw binary (`<data>` / `0x4n`) Apple Property List blobs.

  In Elixir, UTF-8 strings and raw byte blobs are both binaries (`binary()`).
  Wrapping raw plist data in `%Pealist.Data{bytes: binary}` keeps `<string>`
  and `<data>` unambiguously distinct across both XML and `bplist00` codecs.
  """

  @enforce_keys [:bytes]
  defstruct [:bytes]

  @type t :: %__MODULE__{bytes: binary()}

  @spec new(binary()) :: t()
  def new(bytes) when is_binary(bytes), do: %__MODULE__{bytes: bytes}
end
