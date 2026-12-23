import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeAgreement

/-! # 与缺失整表第一次不同的截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e j P i x a A V n z t h α η Q T ρ θ K : M.Domain}

variable (e : Extensional M) in
set_predicate Rth_diff_d / rth_diff_m (ω i t T) in M using e :=
  ⟪¬ Rth_agree_d(ω,i,t,T) ∧ (∀ a ∈ i, Rth_agree_d(ω,a,t,T))⟫

theoremₛ rth_diff_delta_l {n} (ω i t T : Term n) : (rth_diff_m ω i t T).IsDelta0 :=
  .conj (.neg (rth_agree_delta_l ..)) (.forallMem _ (rth_agree_delta_l ..))

theoremₛ Rth_diff_d.unique_l (k : M.Models KP) (oi : M.IsOrdinal i) (oj : M.IsOrdinal j)
    (hi : Rth_diff_d ω i t T) (hj : Rth_diff_d ω j t T) : i = j := by
  rcases KP.ordinal_trichotomy_l k oi oj with eq | lt | gt
  · exact eq
  · exact (hi.1 (hj.2 _ lt)).elim
  exact (hj.1 (hi.2 _ gt)).elim

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include Z hw ot

theoremₛ Rth_table_d.diff_l (oi : M.IsOrdinal i) (sub : M.MemberSubset i ρ)
    (lo : Rth_table_d k ω c X θ n i x Q) (hi : Rth_table_d k ω c X θ n ρ x T) :
    Rth_diff_d ω i t Q ↔ Rth_diff_d ω i t T := by
  refine and_congr (not_congr (lo.agree_l Z hw ot sub hi (fun _ h => h))) ?_
  exact forall_congr' fun a => imp_congr_right fun ai =>
    lo.agree_l Z hw ot sub hi (oi.transitive a ai)

/-- 整表缺失时，每个候选集都在某个最早的真初段与整表不同。
只在查询范围内比较，故候选集中多余的非查询对象不影响结论。 -/
theoremₛ Rth_table_d.first_diff_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal ρ) (wx : M.mem ω X) (rx : M.mem ρ X)
    (hi : Rth_table_d k ω c X θ n ρ x T) (missing : ¬ M.mem T X) (tx : M.mem t X) :
    ∃ i, M.mem i ρ ∧ Rth_diff_d ω i t T := by
  obtainₛ V,read := ⟪i ∈ ρ | ¬ Rth_agree_d(ω,i,t,T)⟫
  have ne : ∃ i, M.mem i V := by
    apply Classical.byContradiction
    intro none
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ set! (z ω a) ⟪⌜rth_scope_m⌝ₚ(ω,a,z)⟫
      delta0 := deltaₛ rth_scope_delta_l .. }
    let η := envₛ[ω,ρ]
    have sat z : φ.toUnarySchema.denote η z ↔ Rth_scope_d ω ρ z := readₛ rth_scope_sat_l Z.1 ..
    haveₛ⟨P,px,cut⟩ := ja_separation_l Z oa lx tx φ η (by rowₛ)
    have eq : P = T := by
      refine Z.1.eq_of_same_members P T fun z =>
        (cut z).trans ((and_congr Iff.rfl (sat z)).trans ?_)
      have exactAt (hz : Rth_scope_d ω ρ z) : M.mem z t ↔ M.mem z T := by
        haveₛ⟨i,ir,scope⟩ := hz.bounded_l Z hw lim
        have ok : Rth_agree_d ω i t T :=
          Classical.byContradiction fun bad => none ⟨i,(read i).mpr ⟨ir,bad⟩⟩
        exact rth_agree_l.mp ok z scope
      exact ⟨fun ⟨zt,hz⟩ => (exactAt hz).mp zt,fun zT => by
        have hz := ((hi.restrict_l Z hw ot (fun _ h => h) hi).mp zT).2
        exact ⟨(exactAt hz).mpr zT,hz⟩⟩
    exact missing (eq ▸ px)
  haveₛ⟨i,iv,least⟩ := KP.mem_minimal_exists_d k ne
  haveₛ⟨ir,bad⟩ := (read i).mp iv
  exact ⟨i,ir,bad,fun a ai => Classical.byContradiction fun no =>
    least a ((read a).mpr ⟨lim.1.transitive _ ir _ ai,no⟩) ai⟩

end YesMetaZFC.SetTheory.InnerModel
