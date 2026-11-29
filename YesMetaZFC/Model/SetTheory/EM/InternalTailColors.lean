import YesMetaZFC.Model.SetTheory.EM.InternalParameters
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DefinableColors
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部项的回归与同值着色

直接读取由公式码给出的原弱 Skolem 值。着色输入是实际的参数模板和序数列，
无须为每个内部元数生成外部公式。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ep_reg_d / ep_reg_m (ω c X u o p l w h s) in M using I :=
  ⟪∃ x a, ep_eval_sat_l(ω, c, X, u, o, p, l, w, s, x) ∧ rd_entry0_sat_l(h, a, s) ∧ x ∈ a⟫


variable (I : kpair_convention_l.Interpretation M) in
/-- 先从全列取首块与末块，再接合头部和末块作为第二个求值输入。 -/
set_predicate Ep_eq_d / ep_eq_m (ω κ c X u o p l w h n k s) in M using I :=
  ⟪∃ a v t₀ t₁ x, Formula.satisfies_isRestriction_iff(a, s, h) ∧ fs_tail_sat_l(k, n, s, v) ∧
    Formula.satisfies_isRestriction_iff(t₀, s, k) ∧ Formula.satisfies_isFunctionFromTo_iff(t₁, k, κ) ∧
    Formula.satisfies_isRestriction_iff(a, t₁, h) ∧ fs_tail_sat_l(h, n, t₁, v) ∧
    ep_eval_sat_l(ω, c, X, u, o, p, l, w, t₀, x) ∧ ep_eval_sat_l(ω, c, X, u, o, p, l, w, t₁, x)⟫


structure Ep_task_d (j d h n k l w : M.Domain) : Prop where
  code : ∃ a b c e, KPair_d M j d a ∧ KPair_d M a h b ∧ KPair_d M b n c ∧ KPair_d M c k e ∧ KPair_d M e l w

set_predicate Ep_task_formula_d / ep_task_m (j b h n k l w) in M satisfies ep_task_formula_l :=
  ⟪∃ v a t e, kpair0_sat_l(j, b, v) ∧ kpair0_sat_l(v, h, a) ∧ kpair0_sat_l(a, n, t) ∧ kpair0_sat_l(t, k, e) ∧
    kpair0_sat_l(e, l, w)⟫

theorem ep_task_sat_l (hE : Extensional M) {d} (σ : Env M d) (j b h n k l w : Term d) :
    Formula.satisfies σ (ep_task_m j b h n k l w) ↔
      Ep_task_d (j.eval σ) (b.eval σ) (h.eval σ) (n.eval σ) (k.eval σ) (l.eval σ) (w.eval σ) := by
  simp only [ep_task_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l hE,Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h⟩,Ep_task_d.code⟩

theorem Ep_task_d.unique_l {j d h n k l w d' h' n' k' l' w' : M.Domain}
    (a : Ep_task_d j d h n k l w) (b : Ep_task_d j d' h' n' k' l' w') :
    d = d' ∧ h = h' ∧ n = n' ∧ k = k' ∧ l = l' ∧ w = w' := by
  obtain ⟨q,r,s,t,jq,qr,rs,st,tv⟩ := a.code
  obtain ⟨q',r',s',t',jq',qr',rs',st',tv'⟩ := b.code
  obtain ⟨eq,rfl⟩ := kpair_injective_l M jq jq'
  obtain ⟨eh,rfl⟩ := kpair_injective_l M qr qr'
  obtain ⟨en,rfl⟩ := kpair_injective_l M rs rs'
  obtain ⟨ek,rfl⟩ := kpair_injective_l M st st'
  exact ⟨eq,eh,en,ek,kpair_injective_l M tv tv'⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ep_test_d / ep_test_m (ω κ c X u o p j s) in M using I :=
  ⟪∃ b h n k l w m, ep_task_sat_l(j, b, h, n, k, l, w) ∧ Formula.satisfies_isOrdinalAddition_iff(m, h, n) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(b, o) ∧ ep_reg_sat_l(ω, c, X, u, o, p, l, w, h, s)) ∨
    ((¬ Formula.satisfies_extensionalEq_iff_eq(b, o)) ∧ ep_eq_sat_l(ω, κ, c, X, u, o, p, l, w, h, n, m, s)))⟫


end YesMetaZFC.SetTheory.Internal
