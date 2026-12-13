defmodule Pealist.DictLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Dict

  def entries?([]), do: true
  def entries?([{_k, _v} | rest]), do: entries?(rest)
  def entries?(_), do: false

  laws "Pealist.Dict algebraic laws" do
    law(erase_then_get(entries, key),
      requires: entries?(entries),
      ensures: Dict.get(Dict.erase(entries, key), key) === :error,
      proof: ~LEAN"""
      have getLast_erase (xs : Lynx.Term) (hxs : «entries?/1» xs = .ok Lynx.Term.true) :
          ∀ acc, (do
            let erased ← Elixir.Pealist.Dict.«erase/2» xs key
            Elixir.Pealist.Dict.«get_last/3» erased key acc) = .ok acc := by
        induction xs using «entries?/1».induct with
        | case1 =>
          intro acc
          simp [Elixir.Pealist.Dict.«erase/2», Elixir.Pealist.Dict.«get_last/3»]
        | case2 k v rest ih =>
          intro acc
          simp [«entries?/1»] at hxs
          have ih' := ih hxs
          unfold Elixir.Pealist.Dict.«erase/2»
          by_cases hEq : Lynx.Term.compareExact (k.fuel key) k key = .eq
          · simp [Erlang.erlang.«=:=/2», hEq, ih']
          · simp [Erlang.erlang.«=:=/2», hEq, Elixir.Pealist.Dict.«get_last/3», ih']
        | case3 other h1 h2 =>
          simp [«entries?/1»] at hxs
      have hvalid : «entries?/1» entries = .ok Lynx.Term.true := by
        simpa [«erase_then_get:requires/2»] using requires
      have hres := getLast_erase entries hvalid (.atom "error")
      simp only [«erase_then_get:ensures/2», Elixir.Pealist.Dict.«get/2»]
      cases hEr : Elixir.Pealist.Dict.«erase/2» entries key with
      | error e => simp [hEr] at hres
      | ok erased =>
        simp [hEr] at hres
        simp [hres, Erlang.erlang.«=:=/2»]
      """
    )

    law(set_then_get(entries, key, val),
      requires: entries?(entries),
      ensures: Dict.get(Dict.set(entries, key, val), key) === {:ok, val},
      proof: ~LEAN"""
      have getLast_erase (xs : Lynx.Term) (hxs : «entries?/1» xs = .ok Lynx.Term.true) :
          ∀ acc, (do
            let erased ← Elixir.Pealist.Dict.«erase/2» xs key
            Elixir.Pealist.Dict.«get_last/3» erased key acc) = .ok acc := by
        induction xs using «entries?/1».induct with
        | case1 =>
          intro acc
          simp [Elixir.Pealist.Dict.«erase/2», Elixir.Pealist.Dict.«get_last/3»]
        | case2 k v rest ih =>
          intro acc
          simp [«entries?/1»] at hxs
          have ih' := ih hxs
          unfold Elixir.Pealist.Dict.«erase/2»
          by_cases hEq : Lynx.Term.compareExact (k.fuel key) k key = .eq
          · simp [Erlang.erlang.«=:=/2», hEq, ih']
          · simp [Erlang.erlang.«=:=/2», hEq, Elixir.Pealist.Dict.«get_last/3», ih']
        | case3 other h1 h2 =>
          simp [«entries?/1»] at hxs
      have getLast_append_key (xs : Lynx.Term) (hxs : «entries?/1» xs = .ok Lynx.Term.true) :
          ∀ acc, (do
            let appended ← Erlang.erlang.«++/2» xs (.cons (.tuple #[key, val]) .nil)
            Elixir.Pealist.Dict.«get_last/3» appended key acc) = .ok (.tuple #[.atom "ok", val]) := by
        induction xs using «entries?/1».induct with
        | case1 =>
          intro acc
          simp [Erlang.erlang.«++/2», Elixir.Pealist.Dict.«get_last/3», Erlang.erlang.«=:=/2»]
        | case2 k v rest ih =>
          intro acc
          simp [«entries?/1»] at hxs
          have ih' := ih hxs
          by_cases hEq : Lynx.Term.compareExact (k.fuel key) k key = .eq
          · simp [Erlang.erlang.«++/2», Elixir.Pealist.Dict.«get_last/3»,
              Erlang.erlang.«=:=/2», hEq, ih']
          · simp [Erlang.erlang.«++/2», Elixir.Pealist.Dict.«get_last/3»,
              Erlang.erlang.«=:=/2», hEq, ih']
        | case3 other h1 h2 =>
          simp [«entries?/1»] at hxs
      have set_in_place_spec (xs : Lynx.Term) (hxs : «entries?/1» xs = .ok Lynx.Term.true) :
          (Elixir.Pealist.Dict.«set_in_place/3» xs key val = .ok (.atom "not_found")) ∨
          (∃ updated, Elixir.Pealist.Dict.«set_in_place/3» xs key val = .ok (.tuple #[.atom "replaced", updated]) ∧
            ∀ acc, Elixir.Pealist.Dict.«get_last/3» updated key acc = .ok (.tuple #[.atom "ok", val])) := by
        induction xs using «entries?/1».induct with
        | case1 =>
          left
          simp [Elixir.Pealist.Dict.«set_in_place/3»]
        | case2 k v rest ih =>
          simp [«entries?/1»] at hxs
          unfold Elixir.Pealist.Dict.«set_in_place/3»
          by_cases hEq : Lynx.Term.compareExact (k.fuel key) k key = .eq
          · right
            have her := getLast_erase rest hxs (.tuple #[.atom "ok", val])
            cases hEr : Elixir.Pealist.Dict.«erase/2» rest key with
            | error e => simp [hEr] at her
            | ok erased =>
              simp [hEr] at her
              refine ⟨.cons (.tuple #[key, val]) erased, by simp [Erlang.erlang.«=:=/2», hEq, hEr], ?_⟩
              intro acc
              simp [Elixir.Pealist.Dict.«get_last/3», Erlang.erlang.«=:=/2», her]
          · rcases ih hxs with hnf | ⟨upd, hupd, hget⟩
            · left
              simp [Erlang.erlang.«=:=/2», hEq, hnf]
            · right
              refine ⟨.cons (.tuple #[k, v]) upd, by simp [Erlang.erlang.«=:=/2», hEq, hupd], ?_⟩
              intro acc
              simp [Elixir.Pealist.Dict.«get_last/3», Erlang.erlang.«=:=/2», hEq, hget]
        | case3 other h1 h2 =>
          simp [«entries?/1»] at hxs
      have hvalid : «entries?/1» entries = .ok Lynx.Term.true := by
        simpa [«set_then_get:requires/3»] using requires
      rcases set_in_place_spec entries hvalid with hnf | ⟨upd, hupd, hget⟩
      · have happ := getLast_append_key entries hvalid (.atom "error")
        simp only [«set_then_get:ensures/3», Elixir.Pealist.Dict.«set/3»,
          Elixir.Pealist.Dict.«get/2», hnf, Lynx.Except.ok_bind]
        cases hApp : Erlang.erlang.«++/2» entries (.cons (.tuple #[key, val]) .nil) with
        | error e => simp [hApp] at happ
        | ok joined =>
          simp [hApp] at happ
          simp [happ, Erlang.erlang.«=:=/2»]
      · simp [«set_then_get:ensures/3», Elixir.Pealist.Dict.«set/3»,
          Elixir.Pealist.Dict.«get/2», hupd, hget, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
