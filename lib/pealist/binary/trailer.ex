defmodule Pealist.Binary.Trailer do
  @moduledoc "Parsed 32-byte `bplist00` binary trailer."

  @enforce_keys [
    :sort_version,
    :offset_int_size,
    :object_ref_size,
    :num_objects,
    :top_object,
    :offset_table_offset
  ]
  defstruct [
    :sort_version,
    :offset_int_size,
    :object_ref_size,
    :num_objects,
    :top_object,
    :offset_table_offset
  ]

  @type t :: %__MODULE__{
          sort_version: non_neg_integer(),
          offset_int_size: 1 | 2 | 4 | 8,
          object_ref_size: 1 | 2 | 4 | 8,
          num_objects: non_neg_integer(),
          top_object: non_neg_integer(),
          offset_table_offset: non_neg_integer()
        }
end
