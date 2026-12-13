defmodule Pealist.DecodeOptions do
  @moduledoc "Configuration options for decoding binary or XML property lists."

  defstruct max_depth: 256,
            max_nodes: 1_000_000,
            duplicate_keys: :last_wins,
            decode_xml_uid_dicts: true,
            dict_format: :map

  @type duplicate_key_strategy :: :last_wins | :preserve_all | :error
  @type dict_format :: :map | :entries
  @type t :: %__MODULE__{
          max_depth: pos_integer(),
          max_nodes: pos_integer(),
          duplicate_keys: duplicate_key_strategy(),
          decode_xml_uid_dicts: boolean(),
          dict_format: dict_format()
        }
end
