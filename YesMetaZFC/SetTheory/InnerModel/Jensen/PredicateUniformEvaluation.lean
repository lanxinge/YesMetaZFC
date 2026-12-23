import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSection

/-! # 在同一低级语言中检验名字与条目
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a V n z t q p u v w B K l : M.Domain}

/-- 名字 u 可以有多个值，故通过存在检验后还要排除双值。 -/
def Rk_many_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop) (u _ : M.Domain) : Prop :=
  ∃ w, M.mem w X ∧ ∃ v, M.mem v X ∧ v ≠ w ∧ Φ u w ∧ Φ u v

/-- 候选码是 ⟨i,u⟩，其中 u 命名查询三元组 ⟨i,q,t⟩。
把界 i 也放在码里，保证含码的传递初段足以检验表的全部条目。 -/
def Rk_good_d (X : M.Domain) (Φ Ψ : M.Domain → M.Domain → Prop) (a p : M.Domain) : Prop :=
  ∃ i, M.mem i X ∧ ∃ u, M.mem u X ∧ ∃ w, M.mem w X ∧ ∃ q, M.mem q X ∧ ∃ t, M.mem t X ∧
  ∃ V, M.mem V X ∧ ∃ x, M.mem x X ∧
    (KPair_d M a i u ∧ KPair_d M p V x ∧ Rd_triple_d w i q t ∧ M.IsOrdinal i ∧ M.MemberSubset t V) ∧
    Φ u w ∧ Ψ w x

/-- 在同一个名字上分别读取候选表中某位和实际理论中该位的真值。 -/
def Rk_bit_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop)
    (Δ : M.Domain → M.Domain → M.Domain → M.Domain → Prop) (a _ : M.Domain) : Prop :=
  ∃ u, M.mem u X ∧ ∃ z, M.mem z X ∧ ∃ w, M.mem w X ∧ ∃ i, M.mem i X ∧ ∃ q, M.mem q X ∧ ∃ t, M.mem t X ∧
    (KPair_d M a u z ∧ Rd_triple_d w i q t) ∧ Φ u w ∧ Δ i q t z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {hs : Spred_d I c X B R} (tr : M.TransitiveSet X)
    {L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_pure_d hs L)
    {Φ Ψ : M.Domain → M.Domain → Prop}
    (name : L (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : L (n := 2) (fun v => Ψ (v 0) (v 1)))
include Z tr rules name

theoremₛ Rdf_pure_d.many_l :
    L (n := 2) (fun v => Rk_many_d X Φ (v 0) (v 1)) := by
  have diff : Rp_form_d hs (l := 4) (fun v => v 0 ≠ v 1) :=
    rp_delta_l Z hs tr
      (set! (v w _ _) ⟪¬ (v = w)⟫) (.neg (.atom ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_neg_iff ..).trans (not_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)))
  have left := rules.rename name (Fin.cases (2 : Fin 4) (fun _ => 1))
  have right := rules.rename name (Fin.cases (2 : Fin 4) (fun _ => 0))
  exact rules.ex (rules.ex (rules.conj (rules.lift diff) (rules.conj left right)))

include matrix in
theoremₛ Rdf_pure_d.good_l :
    L (n := 2) (fun v => Rk_good_d X Φ Ψ (v 0) (v 1)) := by
  have tag : Rp_form_d hs (l := 9) (fun v => KPair_d M (v 7) (v 6) (v 5) ∧
      KPair_d M (v 8) (v 1) (v 0) ∧ Rd_triple_d (v 4) (v 6) (v 3) (v 2) ∧
      M.IsOrdinal (v 6) ∧ M.MemberSubset (v 2) (v 1)) := by
    refine rp_delta_l Z hs tr
      (set! (x V t q w u i a p) ⟪⌜kpair0_m⌝ₚ(a,i,u) ∧ ⌜kpair0_m⌝ₚ(p,V,x) ∧
        ⌜rd_triple0_m⌝ₚ(w,i,q,t) ∧ ⌜KP.ord0_m⌝ₚ(i) ∧ t ⊆ V⟫)
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..)
        (.conj (KP.ord0_delta_l ..) (.atom ..))))) (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_triple0_sat_l Z.1,KP.ord0_sat_l k,
      Formula.satisfies_subset_iff]
    rfl
  have val := rules.rename name (Fin.cases (5 : Fin 9) (fun _ => 4))
  have ok := rules.rename matrix (Fin.cases (4 : Fin 9) (fun _ => 0))
  have trial := rules.conj (rules.lift tag)
    (rules.conj val ok)
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex trial))))))

theoremₛ Rdf_pure_d.bit_l {Δ : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (ask : L (n := 4) (fun v => Δ (v 0) (v 1) (v 2) (v 3))) :
    L (n := 2) (fun v => Rk_bit_d X Φ Δ (v 0) (v 1)) := by
  have tag : Rp_form_d hs (l := 8) (fun v => KPair_d M (v 6) (v 5) (v 4) ∧
      Rd_triple_d (v 3) (v 2) (v 1) (v 0)) :=
    rp_delta_l Z hs tr
      (set! (t q i w z u a _) ⟪⌜kpair0_m⌝ₚ(a,u,z) ∧ ⌜rd_triple0_m⌝ₚ(w,i,q,t)⟫)
      (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (rd_triple0_sat_l Z.1 ..)))
  have val := rules.rename name (Fin.cases (5 : Fin 8) (fun _ => 3))
  let arg : Fin 4 → Fin 8 := fun i => [2,1,0,4].get i
  have trial := rules.conj (rules.lift tag) (rules.conj val (rules.rename ask arg))
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex trial)))))

include matrix in
/-- 四项检验都处于前一级。检验整张表是否相符留给下一次有界比较。 -/
theoremₛ Rdf_pure_d.tests_l {g : Ru_kind M}
    (row : L (n := 3) (fun v => Rk_line_d k ω c X g (v 1) (v 2) (v 0))) :
    L (n := 2) (fun v => Rk_good_d X Φ Ψ (v 0) (v 1)) ∧
    L (n := 2) (fun v => Rk_many_d X Φ (v 0) (v 1)) ∧
    L (n := 2) (fun v => Rk_bit_d X Φ (fun _ _ t z => M.mem z t) (v 0) (v 1)) ∧
    L (n := 2) (fun v => Rk_bit_d X Φ
      (fun i q _ z => Rk_line_d k ω c X g i q z) (v 0) (v 1)) := by
  have mem : Rp_form_d hs (l := 4) (fun v => M.mem (v 3) (v 2)) :=
    rp_delta_l Z hs tr
      (set! (_ _ t z) ⟪z ∈ t⟫) (.mem ..) (by closedₛ) (fun _ => Formula.satisfies_mem_iff ..)
  let arg : Fin 3 → Fin 4 := fun i => [3,0,1].get i
  exact ⟨rules.good_l Z tr name matrix,rules.many_l Z tr name,
    rules.bit_l Z tr name (rules.lift mem),rules.bit_l Z tr name (rules.rename row arg)⟩

end YesMetaZFC.SetTheory.InnerModel
