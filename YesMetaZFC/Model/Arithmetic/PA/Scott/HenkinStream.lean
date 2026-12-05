import YesMetaZFC.Model.Arithmetic.PA.Scott.Witness
import YesMetaZFC.Model.Arithmetic.PA.Scott.Stages

/-! # 带非标准常量的有效 Henkin 公理流

地址的第一分量区分 PA 公理、零号常量的指定位以及存在见证公理。公式码 e 的
见证是常量 e+1，其索引超过正文中出现的全部常量；零号常量因此可独立指定。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective Logic.Arithmetic.Recursive
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive
set_option autoImplicit false
local notation "σ" => lang Nat
local notation "N" => sort_m.num
abbrev Body_m := Formula σ [N] []

def wit_m (p : Body_m) : Sentence σ :=
  .imp (.existsE N p) (p.instantiateTop (const_tm (fm_code nat_sym p + 1)))

def stream_l (c : code_m) (Y : Nat → Bool) (z : Nat) : Option (Sentence σ) :=
  let i := snd_l z
  if fst_l z = 0 then (pa_stream_l i).map base_l.fm else
  if fst_l z = 1 then some (signed_l (bit_sent c (0 : Nat) i) (Y i)) else (fm_at nat_sym [N] [] i).map wit_m

abbrev T_d (c : code_m) (Y : Nat → Bool) := stream_d (d := dom_l (K := Nat)) (stream_l c Y)

variable {c : code_m} {Y : Nat → Bool}

theorem pa_mem_m {p : Sentence signature_m} (hp : Logic.Arithmetic.PA.theory_m p) : T_d c Y (base_l.fm p) := by
  obtain ⟨i, hi⟩ := (pa_stream_m p).mpr hp
  exact ⟨pair_l 0 i, by simp [stream_l, hi]⟩

theorem bit_mem_m (i : Nat) : T_d c Y (signed_l (bit_sent c (0 : Nat) i) (Y i)) :=
  ⟨pair_l 1 i, by simp [stream_l]⟩

theorem wit_mem_m (p : Body_m) : T_d c Y (wit_m p) := ⟨pair_l 2 (fm_code nat_sym p), by simp [stream_l]⟩

theorem cases_m {p : Sentence σ} (h : T_d c Y p) :
    (∃ q : Sentence signature_m, Logic.Arithmetic.PA.theory_m q ∧ base_l.fm q = p) ∨
      (∃ i, signed_l (bit_sent c (0 : Nat) i) (Y i)=p) ∨ ∃ q, wit_m q=p := by
  obtain ⟨z, hz⟩ := h
  unfold stream_l at hz
  split at hz
  · cases e : pa_stream_l (snd_l z) with
    | none => simp [e] at hz
    | some q => exact .inl ⟨q, (pa_stream_m q).mp ⟨_, e⟩, by simpa [e] using hz⟩
  · split at hz
    · exact .inr (.inl ⟨_, Option.some.inj hz⟩)
    · cases e : fm_at (d := dom_l (K := Nat)) nat_sym [N] [] (snd_l z) with
      | none => simp [e] at hz
      | some q => exact .inr (.inr ⟨q, by simpa [e] using hz⟩)

theorem symbols_m : SymbolRec nat_sym (dom_l (K := Nat)) := by
  let f (n : Nat) := opt_l (fun g => pair_l (arith_m.code g) (signature_m.funcDomain g).length) (arith_m.read n)
  have h : Rec_d f := arith_symbol_m
  let g (n : Nat) := if n<4 then f n else pair_l n 0 + 1
  have hg : Rec_d g := Rec_d.if_lt_m .id_m (.const_m 4) h ((Rec_d.id_m.pair_m (.const_m 0)).add_m (.const_m 1))
  have e : g = (fun n => opt_l (fun j => pair_l (nat_sym.code j) (dom_l j).length) (nat_sym.read n)) := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp [g, nat_sym, dom_l, const_dom_m, opt_l, show ¬k+4<4 by omega]
  exact (congrArg Rec_d e).mp hg

private def wit_code_l (c : Nat) : Nat :=
  node_l 6 (pair_l (node_l 9 c) (trans_at 3 (node_l 2 (pair_l (c+1+4) 0)) c))

private theorem wit_code_m (p : Body_m) : fm_code nat_sym (wit_m p) = wit_code_l (fm_code nat_sym p) := by
  simp only [wit_m, fm_code, ← trans_inst_m]
  rfl

private theorem wit_rec_m : Rec_d wit_code_l := by
  have name := Rec_d_node_m (.const_m 2) ((((Rec_d.id_m.add_m (.const_m 1)).add_m (.const_m 4)).pair_m (.const_m 0)))
  exact Rec_d_node_m (.const_m 6) ((Rec_d_node_m (.const_m 9) .id_m).pair_m (trans_rec (.const_m 3) name .id_m))

private theorem raw_rec_m : Rec_d (fun n => opt_l (fm_code nat_sym) (fm_at (d := dom_l (K := Nat)) nat_sym [N] [] n)) := by
  have hs : Rec_d (fun n => state_l 2 1 0 0 n) :=
    (Rec_d.const_m 2).pair_m ((Rec_d.const_m 1).pair_m ((Rec_d.const_m 0).pair_m ((Rec_d.const_m 0).pair_m .id_m)))
  have e : (fun n => decode_l symbols_m (n+1) (state_l 2 1 0 0 n)) =
      (fun n => opt_l (fm_code nat_sym) (fm_at (d := dom_l (K := Nat)) nat_sym [N] [] n)) := by
    funext n; exact (decode_eq_m symbols_m (n+1)).2.2 [N] [] n
  exact e ▸ decode_rec symbols_m (Rec_d.id_m.add_m (.const_m 1)) hs

private theorem witness_rec_m : Rec_d (fun n => opt_l (fm_code nat_sym) ((fm_at nat_sym [N] [] n).map wit_m)) := by
  let raw (n : Nat) := opt_l (fm_code nat_sym) (fm_at (d := dom_l (K := Nat)) nat_sym [N] [] n)
  have h : Rec_d raw := raw_rec_m
  have r := h.if_eq_m (.const_m 0) (.const_m 0) ((wit_rec_m.comp_m (h.sub_m (.const_m 1))).add_m (.const_m 1))
  have cast : (fun n => if raw n=0 then 0 else wit_code_l (raw n-1)+1) =
      (fun n => opt_l (fm_code nat_sym) ((fm_at nat_sym [N] [] n).map wit_m)) := by
    funext n
    cases e : fm_at (d := dom_l (K := Nat)) nat_sym [N] [] n <;> simp [raw, e, opt_l, wit_code_m]
  exact cast ▸ r

/-- 每个地址只读指定实数的一位，语法解析和见证编号全由普通递归程序处理。 -/
theorem stream_rec_m (c : code_m) : ∃ g : Nat → Nat, Rec_d g ∧ ∀ (Y : Nat → Bool) (i : Nat),
    g (pair_l (Oracle.bit_l Y (snd_l i)) i) = opt_l (fm_code nat_sym) (stream_l c Y i) := by
  let p (n : Nat) := opt_l (fun q : {q : Sentence signature_m // Logic.Arithmetic.PA.theory_m q} => fm_code arith_m q.val) (pa_ax_m n)
  have base (n : Nat) : opt_l (fm_code nat_sym) ((pa_stream_l n).map (base_l (K := Nat)).fm) = p n := by
    cases e : pa_ax_m n <;> simp [pa_stream_l, e, p, opt_l, base_l.fm_code_m arith_m nat_sym (fun j => rfl)]
  let tag (z : Nat) := fst_l (snd_l z)
  let idx (z : Nat) := snd_l (snd_l z)
  let b (z : Nat) := fm_code nat_sym (bit_sent c (0 : Nat) (idx z))
  have ht : Rec_d tag := .prim_m (primitive_l.fst_m .right)
  have hi : Rec_d idx := .prim_m (primitive_l.snd_m .right)
  have hb : Rec_d b := (bit_code_m nat_sym (fun _ => rfl) c 0).comp_m hi
  have ep : Rec_d p := pa_ax_rec_m
  have sign := (Rec_d.prim_m primitive_l.left).if_eq_m (.const_m 1) (hb.add_m (.const_m 1))
    ((Rec_d_node_m (.const_m 3) hb).add_m (.const_m 1))
  refine ⟨_, ht.if_eq_m (.const_m 0) (ep.comp_m hi) (ht.if_eq_m (.const_m 1) sign (witness_rec_m.comp_m hi)), ?_⟩
  intro Y i
  simp only [tag, idx, b, fst_pair_l, snd_pair_l, stream_l]
  by_cases z : fst_l i=0
  · simp only [ite_eq_left z]; exact (base _).symm
  · simp only [ite_eq_right z]
    by_cases o : fst_l i=1
    · cases e : Y (snd_l i) <;> simp [o, signed_l, Oracle.bit_l, e, opt_l, fm_code]
    · simp only [ite_eq_right o]

end YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
