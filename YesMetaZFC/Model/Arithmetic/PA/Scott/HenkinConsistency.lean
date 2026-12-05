import YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
import YesMetaZFC.Model.Arithmetic.Numeral

/-! # 有效见证公理流的有限可满足性

在标准自然数上先为零号常量装入指定实数的一段有限位串，再按公式码递增解释见证常量。
新增见证的索引严格大于正文中出现的常量，故之前成立的每条见证公理依然成立。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective
set_option autoImplicit false
local notation "σ" => lang Nat
local notation "N" => sort_m.num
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

private abbrev std_l (v : Nat → Nat) := base_expand_l standard_m v
private abbrev holds_d (v : Nat → Nat) (p : Body_m) (x : Nat) := p.satisfies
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
    obtain ⟨v, h0, good⟩ := ih
    by_cases has : ∃ p : Body_m, fm_code nat_sym p = k
    · obtain ⟨q, hq⟩ := has
      obtain ⟨a, ha⟩ : ∃ a : Nat, (∃ x, holds_d v q x) → holds_d v q a := by
        by_cases ex : ∃ x, holds_d v q x
        · obtain ⟨a, ea⟩ := ex; exact ⟨a, fun _ => ea⟩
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

private def At_d (Y : Nat → Bool) (k : Nat) (θ : Sentence σ) := ∀ v : Nat → Nat,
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
      obtain ⟨i, hi⟩ := eventually_m hc (sub θ List.mem_cons_self)
      obtain ⟨j, hj⟩ := ih (fun p hp => sub p (List.mem_cons_of_mem _ hp))
      refine ⟨max i j, fun k hk p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | e
      · exact hi k (Nat.le_trans (Nat.le_max_left _ _) hk)
      · exact hj k (Nat.le_trans (Nat.le_max_right _ _) hk) p e
  obtain ⟨k, hk⟩ := bound s.sentences s.subset
  obtain ⟨r, _, bits⟩ := StdBit.pack_bits_m (fun i => Y i=true) k
  obtain ⟨v, h0, good⟩ := finite_witness_m r k
  have model : Theory.Models (std_l v) (fun p => p ∈ s.sentences) := fun p hp =>
    hk k (Nat.le_refl _) p hp v (fun i hi => h0 ▸ bits i hi) good
  exact s.derivation.sound model Env.empty (by intro p hp; cases hp)

end YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinStream
