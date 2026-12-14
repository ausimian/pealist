module

public import Elixir.Pealist
public import Elixir.Pealist.Binary.Encode
public import Elixir.Pealist.Xml.Encode
public import Elixir.Pealist.Encoder
public import Elixir.Pealist.CodecLawsTest
public import Erlang.program

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.CodecLawsTest

/-- Binary encoding rejects any non-boolean atom with `{:error, {:unsupported_value, a}}`. -/
theorem encode_binary_rejects_non_bool_atom_proof (a : Lynx.Term)
    (requires : «encode_binary_rejects_non_bool_atom:requires/1» a = .ok Lynx.Term.true) :
    ∃ bound : Nat,
      ∀ depth : Nat,
        bound ≤ depth →
          Lynx.apply «encode_binary_rejects_non_bool_atom:ensures/1» Erlang.program.fun_table
              depth a =
            .ok Lynx.Term.true := by
  have hgk : Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"]
      (Lynx.Term.map
        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.EncodeOptions"),
         (Lynx.Term.atom "deduplicate", Lynx.Term.atom "true"),
         (Lynx.Term.atom "encode_uid_as_xml_dict", Lynx.Term.atom "true"),
         (Lynx.Term.atom "pretty", Lynx.Term.atom "true"),
         (Lynx.Term.atom "sort_dict_keys", Lynx.Term.atom "false")]) =
      [Lynx.Term.atom "Elixir.Pealist.EncodeOptions"] := rfl
  cases a <;> simp [«encode_binary_rejects_non_bool_atom:requires/1», Erlang.erlang.«is_atom/1»] at requires
  rename_i s
  rcases requires with ⟨hnt, hnf⟩
  have hns1 : s ≠ "true" := by intro h; subst h; simp [Erlang.erlang.«=/=/2»] at hnt
  have hns2 : s ≠ "false" := by intro h; subst h; simp [Erlang.erlang.«=/=/2»] at hnf
  have htp : Elixir.Pealist.Encoder.«to_plist/1» (.atom s) = .ok (.atom s) := rfl
  have hgm : ∀ ks, Lynx.Term.getMapKeys ks (.atom s) = [] := fun _ => rfl
  refine ⟨4, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 4 := ⟨depth - 4, by omega⟩
  simp [Lynx.apply, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step, hgk, htp, hgm,
    «encode_binary_rejects_non_bool_atom:ensures/1»,
    Elixir.Pealist.«encode_binary/1», Elixir.Pealist.«encode_binary/2»,
    Elixir.Pealist.«to_encode_options/1»,
    Elixir.Pealist.Binary.Encode.«encode/2»,
    Elixir.Pealist.Binary.Encode.«flatten/5»,
    Elixir.Pealist.Binary.Encode.«flatten_value/5»,
    Erlang.erlang.«is_boolean/1», hns1, hns2, Erlang.erlang.«=:=/2»]

/-- XML encoding rejects any non-boolean atom with `{:error, {:unsupported_value, a}}`. -/
theorem encode_xml_rejects_non_bool_atom_proof (a : Lynx.Term)
    (requires : «encode_xml_rejects_non_bool_atom:requires/1» a = .ok Lynx.Term.true) :
    ∃ bound : Nat,
      ∀ depth : Nat,
        bound ≤ depth →
          Lynx.apply «encode_xml_rejects_non_bool_atom:ensures/1» Erlang.program.fun_table
              depth a =
            .ok Lynx.Term.true := by
  have hgk : Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"]
      (Lynx.Term.map
        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.EncodeOptions"),
         (Lynx.Term.atom "deduplicate", Lynx.Term.atom "true"),
         (Lynx.Term.atom "encode_uid_as_xml_dict", Lynx.Term.atom "true"),
         (Lynx.Term.atom "pretty", Lynx.Term.atom "true"),
         (Lynx.Term.atom "sort_dict_keys", Lynx.Term.atom "false")]) =
      [Lynx.Term.atom "Elixir.Pealist.EncodeOptions"] := rfl
  have hgp : Lynx.Term.getMapKeys [Lynx.Term.atom "pretty"]
      (Lynx.Term.map
        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.EncodeOptions"),
         (Lynx.Term.atom "deduplicate", Lynx.Term.atom "true"),
         (Lynx.Term.atom "encode_uid_as_xml_dict", Lynx.Term.atom "true"),
         (Lynx.Term.atom "pretty", Lynx.Term.atom "true"),
         (Lynx.Term.atom "sort_dict_keys", Lynx.Term.atom "false")]) =
      [Lynx.Term.atom "true"] := rfl
  cases a <;> simp [«encode_xml_rejects_non_bool_atom:requires/1», Erlang.erlang.«is_atom/1»] at requires
  rename_i s
  rcases requires with ⟨hnt, hnf⟩
  have hns1 : s ≠ "true" := by intro h; subst h; simp [Erlang.erlang.«=/=/2»] at hnt
  have hns2 : s ≠ "false" := by intro h; subst h; simp [Erlang.erlang.«=/=/2»] at hnf
  have htp : Elixir.Pealist.Encoder.«to_plist/1» (.atom s) = .ok (.atom s) := rfl
  have hgm : ∀ ks, Lynx.Term.getMapKeys ks (.atom s) = [] := fun _ => rfl
  have hind : Elixir.Pealist.Xml.Encode.«indent/2» (.atom "true") (.integer 0) =
      .ok (Lynx.Term.bitstring ⟨#[]⟩ 0 (by decide)) := by
    simp [Elixir.Pealist.Xml.Encode.«indent/2», Erlang.binary.«copy/2»,
      Lynx.Binary.bytes?, Lynx.Binary.binary]
  refine ⟨2, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  let opts := Lynx.Term.map
    [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.EncodeOptions"),
     (Lynx.Term.atom "deduplicate", Lynx.Term.atom "true"),
     (Lynx.Term.atom "encode_uid_as_xml_dict", Lynx.Term.atom "true"),
     (Lynx.Term.atom "pretty", Lynx.Term.atom "true"),
     (Lynx.Term.atom "sort_dict_keys", Lynx.Term.atom "false")]
  have hwp : ∀ p c r inner e h ind nl,
      Elixir.Pealist.Xml.Encode.«write_plist_value/5»
        (Lynx.Dispatcher.mk p c r (some inner) e h)
        (.atom s) opts (.integer 0) ind nl =
      .ok (.tuple #[.atom "error", .tuple #[.atom "unsupported_value", .atom s]]) := by
    intro p c r inner e h ind nl
    unfold Elixir.Pealist.Xml.Encode.«write_plist_value/5»
    simp [hgm, hns1, hns2]
  have hwv : Elixir.Pealist.Xml.Encode.«write_value/3»
      (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2))
      (.atom s) opts (.integer 0) =
      .ok (.tuple #[.atom "error", .tuple #[.atom "unsupported_value", .atom s]]) := by
    unfold Elixir.Pealist.Xml.Encode.«write_value/3»
    dsimp only [Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
    simp [opts, hgp, hind, htp, hwp]
  simp [Lynx.apply, opts, hgk, hgp, hwv,
    «encode_xml_rejects_non_bool_atom:ensures/1»,
    Elixir.Pealist.«encode_xml/1», Elixir.Pealist.«encode_xml/2»,
    Elixir.Pealist.«to_encode_options/1»,
    Elixir.Pealist.Xml.Encode.«encode/2»,
    Erlang.erlang.«=:=/2»]

end Elixir.Pealist.CodecLawsTest
