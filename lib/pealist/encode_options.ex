defmodule Pealist.EncodeOptions do
  @moduledoc "Configuration options for encoding binary or XML property lists."

  defstruct pretty: true,
            sort_dict_keys: false,
            deduplicate: true,
            encode_uid_as_xml_dict: true

  @type t :: %__MODULE__{
          pretty: boolean(),
          sort_dict_keys: boolean(),
          deduplicate: boolean(),
          encode_uid_as_xml_dict: boolean()
        }
end
