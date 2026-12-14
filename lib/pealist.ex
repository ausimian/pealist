defmodule Pealist do
  @moduledoc """
  Pure Elixir library for encoding and decoding Apple Property Lists in both
  **binary (`bplist00`)** and **XML (`plist 1.0`)** formats, with formal
  Lean 4 laws checked via [Lynx](https://github.com/josevalim/lynx).

  ## Value representation

  | Plist type | Elixir representation |
  |---|---|
  | `<dict>` | `map()` with `String.t()` keys (or `[{String.t(), term()}]` with `dict_format: :entries`) |
  | `<array>` | `list()` |
  | `<string>` | `String.t()` (`binary()`) |
  | `<data>` | `%Pealist.Data{bytes: binary()}` |
  | `<date>` | `%Pealist.Date{seconds_since_2001: ...}` (also encodes `DateTime.t()`) |
  | `<true/>` / `<false/>` | `boolean()` |
  | `<integer>` | `integer()` (full signed 128-bit range in `bplist00`) |
  | `<real>` | `float()` or `%Pealist.Real{value: :nan | :infinity | :neg_infinity | float()}` |
  | `CF$UID` | `%Pealist.Uid{value: non_neg_integer()}` |
  """

  alias Pealist.Binary.{Decode, Encode}
  alias Pealist.{DecodeOptions, EncodeOptions}
  alias Pealist.Xml

  @type format :: :binary | :xml

  @doc """
  Auto-detects whether `bytes` is a binary (`bplist00`) or XML (`plist 1.0`) property list.
  """
  @spec detect_format(binary()) :: format()
  def detect_format(<<"bplist00", _rest::binary>>), do: :binary
  def detect_format(bytes) when is_binary(bytes), do: :xml

  @doc """
  Auto-detects format and decodes either a binary (`bplist00`) or XML (`plist 1.0`) property list.
  """
  @spec decode(binary(), DecodeOptions.t() | keyword()) ::
          {:ok, term()} | {:error, Pealist.Error.decode_error()}
  def decode(bytes, opts \\ []) when is_binary(bytes) do
    opts = to_decode_options(opts)

    case detect_format(bytes) do
      :binary -> Decode.decode(bytes, opts)
      :xml -> Xml.Decode.decode(bytes, opts)
    end
  end

  @doc """
  Decodes a binary (`bplist00`) property list.
  """
  @spec decode_binary(binary(), DecodeOptions.t() | keyword()) ::
          {:ok, term()} | {:error, Pealist.Error.decode_error()}
  def decode_binary(bytes, opts \\ []) when is_binary(bytes) do
    Decode.decode(bytes, to_decode_options(opts))
  end

  @doc """
  Decodes an XML (`plist 1.0`) property list from UTF-8 bytes.
  """
  @spec decode_xml(binary(), DecodeOptions.t() | keyword()) ::
          {:ok, term()} | {:error, Pealist.Error.decode_error()}
  def decode_xml(bytes, opts \\ []) when is_binary(bytes) do
    Xml.Decode.decode(bytes, to_decode_options(opts))
  end

  @doc """
  Encodes `val` into the specified wire format (`:binary` or `:xml`).
  """
  @spec encode(format(), term(), EncodeOptions.t() | keyword()) ::
          {:ok, binary()} | {:error, Pealist.Error.encode_error()}
  def encode(format, val, opts \\ [])

  def encode(:binary, val, opts), do: Encode.encode(val, to_encode_options(opts))
  def encode(:xml, val, opts), do: Xml.Encode.encode(val, to_encode_options(opts))

  @doc """
  Encodes `val` into Apple's binary (`bplist00`) format.
  """
  @spec encode_binary(term(), EncodeOptions.t() | keyword()) ::
          {:ok, binary()} | {:error, Pealist.Error.encode_error()}
  def encode_binary(val, opts \\ []) do
    Encode.encode(val, to_encode_options(opts))
  end

  @doc """
  Encodes `val` into Apple's XML (`plist 1.0`) format.
  """
  @spec encode_xml(term(), EncodeOptions.t() | keyword()) ::
          {:ok, String.t()} | {:error, Pealist.Error.encode_error()}
  def encode_xml(val, opts \\ []) do
    Xml.Encode.encode(val, to_encode_options(opts))
  end

  defp to_decode_options([]), do: %DecodeOptions{}
  defp to_decode_options(%DecodeOptions{} = opts), do: opts
  defp to_decode_options(opts) when is_list(opts), do: apply_decode_opts(opts, %DecodeOptions{})

  defp apply_decode_opts([], acc), do: acc

  defp apply_decode_opts([{:max_depth, v} | rest], acc),
    do: apply_decode_opts(rest, %{acc | max_depth: v})

  defp apply_decode_opts([{:max_nodes, v} | rest], acc),
    do: apply_decode_opts(rest, %{acc | max_nodes: v})

  defp apply_decode_opts([{:duplicate_keys, v} | rest], acc),
    do: apply_decode_opts(rest, %{acc | duplicate_keys: v})

  defp apply_decode_opts([{:decode_xml_uid_dicts, v} | rest], acc),
    do: apply_decode_opts(rest, %{acc | decode_xml_uid_dicts: v})

  defp apply_decode_opts([{:dict_format, v} | rest], acc),
    do: apply_decode_opts(rest, %{acc | dict_format: v})

  defp apply_decode_opts([{k, _v} | _rest], acc),
    do: :erlang.error(%KeyError{key: k, term: acc})

  defp to_encode_options([]), do: %EncodeOptions{}
  defp to_encode_options(%EncodeOptions{} = opts), do: opts
  defp to_encode_options(opts) when is_list(opts), do: apply_encode_opts(opts, %EncodeOptions{})

  defp apply_encode_opts([], acc), do: acc

  defp apply_encode_opts([{:pretty, v} | rest], acc),
    do: apply_encode_opts(rest, %{acc | pretty: v})

  defp apply_encode_opts([{:sort_dict_keys, v} | rest], acc),
    do: apply_encode_opts(rest, %{acc | sort_dict_keys: v})

  defp apply_encode_opts([{:deduplicate, v} | rest], acc),
    do: apply_encode_opts(rest, %{acc | deduplicate: v})

  defp apply_encode_opts([{:encode_uid_as_xml_dict, v} | rest], acc),
    do: apply_encode_opts(rest, %{acc | encode_uid_as_xml_dict: v})

  defp apply_encode_opts([{k, _v} | _rest], acc),
    do: :erlang.error(%KeyError{key: k, term: acc})
end
