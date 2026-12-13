defprotocol Pealist.Encoder do
  @moduledoc """
  Protocol for converting Elixir structs and custom values into plist-encodable
  terms (`map()`, `list()`, `String.t()`, `boolean()`, `integer()`, `float()`,
  `%Pealist.Data{}`, `%Pealist.Date{}`, `%Pealist.Uid{}`, `%Pealist.Real{}`).
  """

  @fallback_to_any true
  @spec to_plist(t()) :: term()
  def to_plist(value)
end

defimpl Pealist.Encoder, for: Any do
  def to_plist(value), do: value
end

defimpl Pealist.Encoder, for: DateTime do
  def to_plist(dt), do: Pealist.Date.from_datetime(dt)
end
