import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFinite
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder

/-! # 纯理论标准参数及最大不同位
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω e P i x a b z h D Q T W ξ ρ θ K l : M.Domain}

variable (l : M.Models KP) in
/-- 本级的候选参数只保留不低于投射的有限多个序数。 -/
set_predicate Rp_param_d / rp_param_m (ω θ ρ P) in M using (kp_pair_l l) :=
  ⟪Finite_d(ω,P) ∧ P ⊆ θ ∧ ∀ i ∈ P, ρ ⊆ i⟫

set_predicate Rp_tail_d / rp_tail_m (P ξ Q) in M :=
  ⟪∀ i, i ∈ Q ↔ i ∈ P ∧ ξ ∈ i⟫

/-- 在每个高位 ξ，关于所有更高坐标的 ξ 理论确实在原层中。 -/
set_predicate Rp_solid_d / rp_solid_m (D P h) in M using (Extensional M) :=
  ⟪∀ ξ ∈ P, ∃ Q, Rp_tail_d(P,ξ,Q) ∧ Rp_data_d(D,ξ,Q,h)⟫

variable (l : M.Models KP) in
/-- 纯理论标准参数。满高度取空参数，真投射取使整表缺失的最小高参数。
h 是固定的低级常量包。 -/
set_predicate Rp_std_d / rp_std_m (ω θ D ρ P h) in M using l,l.1 :=
  ⟪Rp_param_d(ω,θ,ρ,P) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(ρ,θ) ∧ (∀ x, x ∉ P)) ∨
      (ρ ∈ θ ∧ ¬ Rp_data_d(D,ρ,P,h))) ∧
    ∀ Q, Rp_param_d(ω,θ,ρ,Q) → Op_lt_d(Q,P) → Rp_data_d(D,ρ,Q,h)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rp_tail_l (P ξ : M.Domain) : ∃ Q, Rp_tail_d P ξ Q := by
  obtainₛ Q,cut := ⟪i ∈ P | ξ ∈ i⟫
  exact ⟨Q,cut⟩

/-- 在降序字典序的最大不同位 ξ，较小参数恰为共同高尾加上 ξ 以下的有限集。 -/
theoremₛ rp_split_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (fp : Finite_d I ω P) (sp : M.MemberSubset P θ) (fq : Finite_d I ω Q) (sq : M.MemberSubset Q θ)
    (lt : ∃ i, M.mem i P ∧ ¬ M.mem i Q ∧ M.MemberSubset a i ∧ ∀ x, M.mem x Q → ¬ M.mem x P → M.mem x i) :
    ∃ ξ W, M.mem ξ P ∧ M.MemberSubset a ξ ∧ Finite_d I ω W ∧ M.MemberSubset W ξ ∧
      ∀ T, Rp_tail_d P ξ T → ∀ z, M.mem z Q ↔ M.mem z T ∨ M.mem z W := by
  haveₛ⟨b,bp,bq,ab,earlier⟩ := lt
  obtainₛ D,cut := ⟪i ∈ P | i ∉ Q⟫
  have dp : M.MemberSubset D P := fun _ h => ((cut _).mp h).1
  haveₛ⟨ξ,hit,largest⟩ := ZF.finite_max_l I Z hw ot (ZF.finite_subset_l I Z fp dp)
    (fun _ h => sp _ (dp _ h)) ⟨b,(cut _).mpr ⟨bp,bq⟩⟩
  haveₛ⟨xp,xq⟩ := (cut _).mp hit
  have ox := ot.mem (sp _ xp)
  have ax : M.MemberSubset a ξ := fun _ h =>
    (largest _ ((cut _).mpr ⟨bp,bq⟩)).elim (fun e => ox.transitive _ e _ (ab _ h)) (fun e => e ▸ ab _ h)
  obtainₛ W,low := ⟪z ∈ Q | z ∈ ξ⟫
  refine ⟨ξ,W,xp,ax,ZF.finite_subset_l I Z fq (fun _ h => ((low _).mp h).1),
    fun _ h => ((low _).mp h).2,fun T tail z => ?_⟩
  rw [tail,low]
  constructor
  · intro zq
    rcases KP.ordinal_trichotomy_l k (ot.mem (sq _ zq)) ox with eq | lt | gt
    · exact (xq (eq ▸ zq)).elim
    · exact .inr ⟨zq,lt⟩
    refine .inl ⟨Classical.byContradiction fun zp => ?_,gt⟩
    have zb := earlier z zq zp
    have zx := (largest _ ((cut _).mpr ⟨bp,bq⟩)).elim (fun h => ox.transitive _ h _ zb) (fun e => e ▸ zb)
    exact KP.mem_irrefl_d k ξ (ox.transitive _ zx _ gt)
  rintro (⟨zp,xz⟩ | h)
  · apply Classical.byContradiction
    intro no
    rcases largest _ ((cut _).mpr ⟨zp,no⟩) with lt | eq
    · exact KP.mem_irrefl_d k _ (ox.transitive _ lt _ xz)
    exact KP.mem_irrefl_d k ξ (eq ▸ xz)
  exact h.1

end YesMetaZFC.SetTheory.InnerModel
