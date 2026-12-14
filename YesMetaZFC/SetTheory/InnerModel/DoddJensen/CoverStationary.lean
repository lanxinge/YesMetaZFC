import YesMetaZFC.SetTheory.InnerModel.DoddJensen.StationaryTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRepeat

/-! # 完整原像给出的幂集编号初段

编号在取壳之前选定。任一来自 K 的临界点子集，由其逆坍塌像的早期编号读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q P e f : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

theoremₛ Dj_lift_d.early_l (hw : M.IsOmega ω) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (pow : Dj_power_d k ω δ P) (num : M.IsSetInjectionFromTo I e P δ)
    (fe : Rd_entry_d f e j) (agree : Dj_agree_d k ω κ Q A) :
    Dj_early_d k ω P e κ := by
  intro x xk cx
  have xa := agree x cx (.inl xk)
  have m := h.toLr_map_d
  obtain_dep ⟨y,xy⟩ := m.value_l (h.subLevel x xa)
  have yd : M.MemberSubset y δ := by
    have eq := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1)) (by simp -implicitDefEqProofs)
      (.atom ..) ⟨Fin.cases x (fun _ => κ),fun _ => x⟩ ⟨Fin.cases y (fun _ => δ),fun _ => y⟩
      (Fin.cases xy (fun _ => h.move))
    simp only [Formula.satisfies_subset_iff] at eq
    exact eq.mp xk
  have yp := (pow y).mpr ⟨yd,h.target x y xa xy⟩
  obtain_dep ⟨i,_,yi⟩ := num.1.2.2 y yp
  exact ⟨y,yp,i,h.index_low_l Z hw xy fe num yi,yi,fun z zk => m.mem_l Z hw (h.fixed z zk) xy⟩

 /-- L 的每个平稳子集都能被 K 的某个子集平稳分裂。 -/
def Dj_splitting_d (p : M.Models KP) (ω δ L : M.Domain) : Prop :=
  ∀ S, Oc_stationary_d δ S → M.MemberSubset S L →
    ∃ A, Dj_core_d p ω A ∧ Oc_splits_d δ S A

end YesMetaZFC.SetTheory.InnerModel
