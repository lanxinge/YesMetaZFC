import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.Collapse.RelationSyntax

/-! # 传递集合成员的实际诱导截面 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 传递母行中一个实际对象的隶属模型，恰是该对象的完整诱导截面。 -/
theorem smem_cut_l (kp : M.Models KP) {c d U R X S : M.Domain} (src : Smem_d (kp_pair_l kp) c U R)
    (tr : M.TransitiveSet U) (xU : M.mem X U) (dst : Smem_d (kp_pair_l kp) d X S) :
    Ssub_d (kp_pair_l kp) c d U R X S ∧ ∀ x, M.mem x X ↔ Rd_entry_d x X R := by
  refine ⟨⟨src.1,dst.1,tr X xU,?_⟩,fun x => ⟨fun h => (src.2 x X).mpr ⟨tr X xU x h,xU,h⟩,
    fun h => ((src.2 x X).mp h).2.2⟩⟩
  intro x y
  exact (dst.2 x y).trans (and_congr_right fun hx => and_congr_right fun hy =>
    ((src.2 x y).trans ((and_iff_right (tr X xU x hx)).trans (and_iff_right (tr X xU y hy)))).symm)

end YesMetaZFC.SetTheory.Internal
