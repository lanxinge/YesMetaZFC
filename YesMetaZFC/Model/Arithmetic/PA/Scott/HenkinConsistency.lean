import YesMetaZFC.Model.Arithmetic.PA.Scott.Witness
import YesMetaZFC.Model.Arithmetic.PA.Scott.Stages
import YesMetaZFC.Model.Arithmetic.Numeral

section _merged_0_HenkinStream
/-! # 带非标准常量的有效 Henkin 公理流

地址的第一分量区分 PA 公理、零号常量的指定位以及存在见证公理。公式码 e 的
见证是常量 e+1，其索引超过正文中出现的全部常量；零号常量因此可独立指定。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective Logic.Arithmetic.Recursive
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive
set_option autoImplicit false
local_alias "σ" => lang Nat
local_alias "N" => sort_m.num
noncomputable abbrev Body_m := Formula σ [N] []

noncomputable def wit_m (p : Body_m) : Sentence σ :=
  .imp (.existsE N p) (p.instantiateTop (const_tm (fm_code nat_sym p + 1)))

noncomputable def stream_l (c : code_m) (Y : Nat → Bool) (z : Nat) : Option (Sentence σ) :=
  let i := snd_l z
  if fst_l z = 0 then (pa_stream_l i).map base_l.fm else
  if fst_l z = 1 then some (signed_l (bit_sent c (0 : Nat) i) (Y i)) else (fm_at nat_sym [N] [] i).map wit_m

noncomputable abbrev T_d (c : code_m) (Y : Nat → Bool) := stream_d (d := dom_l (K := Nat)) (stream_l c Y)

variable {c : code_m} {Y : Nat → Bool}

theorem pa_mem_m {p : Sentence signature_m} (hp : Logic.Arithmetic.PA.theory_m p) : T_d c Y (base_l.fm p) := by
  obtain_dep ⟨i, hi⟩ := (pa_stream_m p).mpr hp
  exact ⟨pair_l 0 i, by simp [stream_l, hi]⟩

theorem bit_mem_m (i : Nat) : T_d c Y (signed_l (bit_sent c (0 : Nat) i) (Y i)) :=
  ⟨pair_l 1 i, by simp [stream_l]⟩

theorem wit_mem_m (p : Body_m) : T_d c Y (wit_m p) := ⟨pair_l 2 (fm_code nat_sym p), by simp [stream_l]⟩

theorem cases_m {p : Sentence σ} (h : T_d c Y p) :
    (∃ q : Sentence signature_m, Logic.Arithmetic.PA.theory_m q ∧ base_l.fm q = p) ∨
      (∃ i, signed_l (bit_sent c (0 : Nat) i) (Y i)=p) ∨ ∃ q, wit_m q=p := by
  obtain_dep ⟨z, hz⟩ := h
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

private noncomputable def wit_code_l (c : Nat) : Nat :=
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
end _merged_0_HenkinStream

section _merged_1_HenkinConsistency
/-! # 有效见证公理流的有限可满足性

在标准自然数上先为零号常量装入指定实数的一段有限位串，再按公式码递增解释见证常量。
新增见证的索引严格大于正文中出现的常量，故之前成立的每条见证公理依然成立。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective
set_option autoImplicit false
local_alias "σ" => lang Nat
local_alias "N" => sort_m.num
universe u

theorem witness_true_m (B : Structure.{0,0,0,u} σ) (p : Body_m) :
    (wit_m p).TrueIn B ↔ (p.existsE N).TrueIn B → p.satisfies
      (Env.empty.pushBound (const_val B (fm_code nat_sym p+1))) := by
  change ((Formula.existsE N p).TrueIn B → (p.instantiateTop _).TrueIn B) ↔ _
  simp only [Formula.TrueIn, Formula.satisfies_instantiateTop, const_eval_m]

variable {c : Logic.Arithmetic.PrimitiveRecursive.code_m} {Y : Nat → Bool}

theorem signed_true_m (B : Structure.{0,0,0,0} σ) (hb : Theory.Models (base_l.red B) Logic.Arithmetic.PA.theory_m)
    (hc : ∀ i, Logic.Arithmetic.PrimitiveRecursive.eval_l c i = 2^i) (Y : Nat → Bool) (i : Nat) :
    (signed_l (bit_sent c (0 : Nat) i) (Y i)).TrueIn B ↔ (StdBit.bit_d (A := base_l.red B) (const_val B 0) i ↔ Y i=true) := by
  have bit := bit_sent_m B hb c hc 0 i
  cases e : Y i with
  | true => simpa only [signed_l, e, ite_true, iff_true] using bit
  | false =>
    change (¬(bit_sent c (0 : Nat) i).TrueIn B) ↔ (_ ↔ false=true)
    simpa using not_congr bit

theorem witnesses_m {B : Structure.{0,0,0,0} σ} (h : Theory.Models B (T_d c Y)) : witnesses_d B :=
  fun p hp => ⟨fm_code nat_sym p+1, (witness_true_m B p).mp (h _ (wit_mem_m p)) hp⟩

private noncomputable abbrev std_l (v : Nat → Nat) := base_expand_l standard_m v
private noncomputable abbrev holds_d (v : Nat → Nat) (p : Body_m) (x : Nat) := p.satisfies
  ((Env.empty (M := std_l v)).pushBound (show (std_l v).Carrier N from x))

private theorem agree_m {k : Nat} {v w : Nat → Nat} (a : ∀ j < k, v j = w j)
    (p : Body_m) (hp : fm_code nat_sym p < k) (x : Nat) : holds_d v p x ↔ holds_d w p x := by
  obtain ⟨q, rfl⟩ := formula_bound p hp
  let L (f : Nat → Nat) := (all_l k).red (std_l f)
  let ρ (f : Nat → Nat) : Env (L f) [N] [] := Env.empty.pushBound (show (L f).Carrier N from x)
  have bound (f : Nat → Nat) : holds_d f ((all_l k).fm q) x ↔ q.satisfies (ρ f) := by
    have eq : (all_l k).env (M := std_l f) (ρ f) =
        (Env.empty (M := std_l f)).pushBound (show (std_l f).Carrier N from x) := by
      apply Env.ext
      · intro s i; cases i with | here => rfl | there i => cases i
      · intro s i; cases i
    exact (Iff.of_eq (congrArg (fun ν => ((all_l k).fm q).satisfies ν) eq.symm)).trans ((all_l k).sat_m (ρ f) q)
  let e : Str_emb (L v) (L w) := {
    map := fun _ n => n
    map_injective := fun _ _ _ eq => eq
    relation_iff := fun r => nomatch r
    function_eq := fun r ts => by
      cases r with
      | inl r => exact (congrArg (standard_m.funcInterp r) (Values.map_id ts)).symm
      | inr i => cases ts; exact a i i.isLt }
  have env : (ρ v).map e.map = ρ w := by
    apply Env.ext
    · intro s i; cases i with | here => rfl | there i => cases i
    · intro s i; cases i
  exact (bound v).trans ((e.formula_iff (fun _ n => ⟨n, rfl⟩) q (ρ v)).trans
    ((Iff.of_eq (congrArg (fun ν => q.satisfies ν) env)).trans (bound w).symm))

private theorem finite_witness_m (r k : Nat) : ∃ v : Nat → Nat, v 0 = r ∧
    ∀ p : Body_m, fm_code nat_sym p < k → (wit_m p).TrueIn (std_l v) := by
  induction k with
  | zero => exact ⟨fun _ => r, rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ k ih =>
    obtain_dep ⟨v, h0, good⟩ := ih
    by_cases has : ∃ p : Body_m, fm_code nat_sym p = k
    · obtain_dep ⟨q, hq⟩ := has
      obtain ⟨a, ha⟩ : ∃ a : Nat, (∃ x, holds_d v q x) → holds_d v q a := by
        by_cases ex : ∃ x, holds_d v q x
        · obtain_dep ⟨a, ea⟩ := ex; exact ⟨a, fun _ => ea⟩
        · exact ⟨0, fun h => (ex h).elim⟩
      let w (j : Nat) := if j=k+1 then a else v j
      have agree (j : Nat) (hj : j < k+1) : v j = w j := (ite_eq_right (Nat.ne_of_lt hj)).symm
      refine ⟨w, (agree 0 (Nat.zero_lt_succ _)).symm.trans h0, ?_⟩
      intro p hp
      have tr := agree_m agree p hp
      apply (witness_true_m _ p).mpr
      rintro ⟨x, hx⟩
      have old : ∃ x, holds_d v p x := ⟨x, (tr x).mpr hx⟩
      change holds_d w p (w (fm_code nat_sym p+1))
      by_cases ec : fm_code nat_sym p=k
      · cases fm_inj nat_sym (ec.trans hq.symm)
        rw [ec, show w (k+1) = a from ite_eq_left rfl]
        exact (tr a).mp (ha old)
      · have lt : fm_code nat_sym p < k := by omega
        rw [←agree _ (Nat.succ_lt_succ lt)]
        exact (tr _).mp ((witness_true_m _ p).mp (good p lt) old)
    · exact ⟨v, h0, fun p hp => good p (by have neq : fm_code nat_sym p ≠ k := fun e => has ⟨p, e⟩; omega)⟩

private noncomputable def At_d (Y : Nat → Bool) (k : Nat) (θ : Sentence σ) := ∀ v : Nat → Nat,
    (∀ i < k, (v 0).testBit i=true ↔ Y i=true) →
    (∀ p : Body_m, fm_code nat_sym p < k → (wit_m p).TrueIn (std_l v)) → θ.TrueIn (std_l v)

private theorem eventually_m (hc : ∀ i, Logic.Arithmetic.PrimitiveRecursive.eval_l c i = 2^i)
    {θ : Sentence σ} (h : T_d c Y θ) : ∃ b, ∀ k ≥ b, At_d Y k θ := by
  rcases cases_m h with ⟨q, hq, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩
  · refine ⟨0, fun _ _ v _ _ => ?_⟩
    rw [base_l.true_m, base_expand_red_m]
    exact pa_models_m q hq
  · refine ⟨i+1, fun k hk v digits _ => ?_⟩
    have hb : Theory.Models (base_l.red (std_l v)) Logic.Arithmetic.PA.theory_m := by
      rw [base_expand_red_m]; exact pa_models_m
    apply (signed_true_m _ hb hc Y i).mpr
    have num (n : Nat) : Numeral.value_l (ℳ := base_l.red (std_l v)) n = n := by
      induction n with | zero => rfl | succ n ih => exact congrArg Nat.succ ih
    change StdBit.bit_d (A := base_l.red (std_l v)) (v 0) i ↔ Y i=true
    rw [←num (v 0)]
    exact (StdBit.numeral_bit_m hb _ _).trans (digits i hk)
  · exact ⟨fm_code nat_sym p+1, fun k hk _ _ good => good p hk⟩

theorem consistent_m (hc : ∀ i, Logic.Arithmetic.PrimitiveRecursive.eval_l c i = 2^i) (Y : Nat → Bool) :
    Derives.Consistent (T_d c Y) (free := []) [] := by
  intro bad
  obtain ⟨s⟩ := Derives.finiteTheorySupport bad
  have bound (l : List (Sentence σ)) (sub : ∀ θ ∈ l, T_d c Y θ) : ∃ b, ∀ k ≥ b, ∀ θ ∈ l, At_d Y k θ := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons θ l ih =>
      obtain_dep ⟨i, hi⟩ := eventually_m hc (sub θ List.mem_cons_self)
      obtain_dep ⟨j, hj⟩ := ih (fun p hp => sub p (List.mem_cons_of_mem _ hp))
      refine ⟨max i j, fun k hk p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | e
      · exact hi k (Nat.le_trans (Nat.le_max_left _ _) hk)
      · exact hj k (Nat.le_trans (Nat.le_max_right _ _) hk) p e
  obtain_dep ⟨k, hk⟩ := bound s.sentences s.subset
  obtain_dep ⟨r, _, bits⟩ := StdBit.pack_bits_m (fun i => Y i=true) k
  obtain_dep ⟨v, h0, good⟩ := finite_witness_m r k
  have model : Theory.Models (std_l v) (fun p => p ∈ s.sentences) := fun p hp =>
    hk k (Nat.le_refl _) p hp v (fun i hi => h0 ▸ bits i hi) good
  exact s.derivation.sound model Env.empty (by intro p hp; cases hp)

end YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
end _merged_1_HenkinConsistency
