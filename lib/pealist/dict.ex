defmodule Pealist.Dict do
  @moduledoc """
  Pure ordered key-value list operations and duplicate-key policy enforcement
  for Property List dictionaries.

  Written with pure structural recursion so Lynx can translate and verify
  algebraic dictionary laws directly in Lean 4.
  """

  @type entry :: {String.t(), term()}
  @type entries :: [entry()]

  @doc """
  Applies `strategy` (`:last_wins`, `:preserve_all`, or `:error`) to a list of
  `{key, value}` pairs.
  """
  @spec normalize_entries(entries(), :last_wins | :preserve_all | :error) ::
          {:ok, entries()} | {:error, {:duplicate_key, String.t()}}
  def normalize_entries(entries, :preserve_all), do: {:ok, entries}

  def normalize_entries(entries, :error) do
    case check_unique(entries, []) do
      :ok -> {:ok, entries}
      {:error, _} = err -> err
    end
  end

  def normalize_entries(entries, :last_wins) do
    {:ok, dedup_last_wins(entries, [])}
  end

  defp check_unique([], _seen), do: :ok

  defp check_unique([{k, _v} | rest], seen) do
    case member_key?(seen, k) do
      true -> {:error, {:duplicate_key, k}}
      false -> check_unique(rest, [k | seen])
    end
  end

  defp member_key?([], _key), do: false
  defp member_key?([k | _rest], key) when k === key, do: true
  defp member_key?([_ | rest], key), do: member_key?(rest, key)

  defp dedup_last_wins([], acc), do: :lists.reverse(acc)

  defp dedup_last_wins([{k, v} | rest], acc) do
    case has_key?(acc, k) do
      true -> dedup_last_wins(rest, replace_existing(acc, k, v))
      false -> dedup_last_wins(rest, [{k, v} | acc])
    end
  end

  defp has_key?([], _key), do: false
  defp has_key?([{k, _} | _rest], key) when k === key, do: true
  defp has_key?([_ | rest], key), do: has_key?(rest, key)

  defp replace_existing([], _key, _val), do: []
  defp replace_existing([{k, _} | rest], key, val) when k === key, do: [{key, val} | rest]
  defp replace_existing([entry | rest], key, val), do: [entry | replace_existing(rest, key, val)]

  @doc """
  Looks up the last value associated with `key` in `entries`.
  """
  @spec get(entries(), String.t()) :: {:ok, term()} | :error
  def get(entries, key), do: get_last(entries, key, :error)

  defp get_last([], _key, acc), do: acc
  defp get_last([{k, v} | rest], key, _acc) when k === key, do: get_last(rest, key, {:ok, v})
  defp get_last([_ | rest], key, acc), do: get_last(rest, key, acc)

  @doc """
  Sets `key` to `val` in `entries` (replacing any existing entries for `key` so
  that `get(set(entries, key, val), key) === {:ok, val}`).
  """
  @spec set(entries(), String.t(), term()) :: entries()
  def set(entries, key, val) do
    case set_in_place(entries, key, val) do
      {:replaced, updated} -> updated
      :not_found -> entries ++ [{key, val}]
    end
  end

  defp set_in_place([], _key, _val), do: :not_found

  defp set_in_place([{k, _} | rest], key, val) when k === key do
    {:replaced, [{key, val} | erase(rest, key)]}
  end

  defp set_in_place([entry | rest], key, val) do
    case set_in_place(rest, key, val) do
      {:replaced, updated} -> {:replaced, [entry | updated]}
      :not_found -> :not_found
    end
  end

  @doc """
  Removes all occurrences of `key` from `entries`.
  """
  @spec erase(entries(), String.t()) :: entries()
  def erase([], _key), do: []
  def erase([{k, _} | rest], key) when k === key, do: erase(rest, key)
  def erase([entry | rest], key), do: [entry | erase(rest, key)]

  @doc """
  Materializes normalized entries into either an Elixir map (`:map`) or ordered
  list of `{key, value}` tuples (`:entries`).
  """
  @spec build(entries(), :last_wins | :preserve_all | :error, :map | :entries) ::
          {:ok, map() | entries()} | {:error, {:duplicate_key, String.t()}}
  def build(entries, strategy, dict_format) do
    case normalize_entries(entries, strategy) do
      {:error, _} = err ->
        err

      {:ok, normalized} ->
        case dict_format do
          :entries -> {:ok, normalized}
          :map -> {:ok, :maps.from_list(normalized)}
        end
    end
  end

  @doc """
  Converts an Elixir map or ordered `{key, value}` list into sorted or unsorted
  entries for encoding.
  """
  @spec to_entries(map() | [{term(), term()}], boolean()) :: [{term(), term()}]
  def to_entries(dict, sort?) when is_map(dict) do
    entries = Map.to_list(dict)
    if sort?, do: :lists.sort(fn {k1, _}, {k2, _} -> k1 <= k2 end, entries), else: entries
  end

  def to_entries(entries, sort?) when is_list(entries) do
    if sort?, do: :lists.sort(fn {k1, _}, {k2, _} -> k1 <= k2 end, entries), else: entries
  end
end
