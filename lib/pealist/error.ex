defmodule Pealist.Error do
  @moduledoc """
  Structured decode and encode error types for binary and XML property lists.
  """

  alias Pealist.Xml.Pos

  @type decode_error ::
          {:unexpected_eof, non_neg_integer(), String.t()}
          | {:invalid_header, String.t()}
          | {:invalid_trailer, String.t()}
          | {:invalid_offset, non_neg_integer(), non_neg_integer()}
          | {:invalid_object_ref, non_neg_integer(), non_neg_integer()}
          | {:unknown_marker, non_neg_integer(), non_neg_integer()}
          | {:unsupported_object, non_neg_integer(), String.t()}
          | {:invalid_integer, non_neg_integer(), String.t()}
          | {:invalid_float, non_neg_integer(), String.t()}
          | {:invalid_string, non_neg_integer(), String.t()}
          | {:invalid_utf16, non_neg_integer(), String.t()}
          | {:invalid_base64, non_neg_integer(), String.t()}
          | {:invalid_date, non_neg_integer(), String.t()}
          | {:non_string_dict_key, non_neg_integer()}
          | {:duplicate_key, String.t()}
          | {:cycle_detected, non_neg_integer()}
          | {:max_depth_exceeded, non_neg_integer()}
          | {:max_nodes_exceeded, non_neg_integer()}
          | {:xml_syntax, Pos.t(), String.t()}
          | {:unexpected_tag, Pos.t(), String.t(), String.t()}
          | {:type_mismatch, String.t(), String.t()}
          | {:missing_key, String.t()}
          | {:invalid_value, String.t(), String.t()}

  @type encode_error ::
          {:int_out_of_range, integer()}
          | {:uid_out_of_range, integer()}
          | {:uid_not_supported_in_xml, non_neg_integer()}
          | {:invalid_date, term(), String.t()}
          | {:invalid_utf8, binary()}
          | {:invalid_xml_char, non_neg_integer()}
          | {:too_many_objects, non_neg_integer()}
          | {:offset_overflow, non_neg_integer()}
          | {:unsupported_value, term()}
end
