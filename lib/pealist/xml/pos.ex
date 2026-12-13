defmodule Pealist.Xml.Pos do
  @moduledoc "1-based line and column source position for XML diagnostics."

  @enforce_keys [:byte_offset, :line, :col]
  defstruct [:byte_offset, :line, :col]

  @type t :: %__MODULE__{
          byte_offset: non_neg_integer(),
          line: pos_integer(),
          col: pos_integer()
        }
end
