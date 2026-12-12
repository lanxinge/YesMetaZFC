import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 成员满嵌入下的内部有限集合

将目标模型中的有限序数枚举拉回，并反射双射条目。两个模型由此识别同一内部有限性。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem image_finite_set_iff_l (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω X : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω X ↔ Finite_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e X) := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  let I := kp_pair_l k
  let J := kp_pair_l l
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  refine ⟨fun ⟨n, hn, f, hf⟩ => ⟨e n, mem.mpr hn, e f, KP.kp_injection_image_l k l e ei full hf⟩, ?_⟩
  rintro ⟨n, hn, h⟩
  obtain_dep ⟨m, g, hm, _, bij⟩ := ZF.small_enumeration_l J W (ZF.omega_cardinal_l J W hw') hn h
  obtain_dep ⟨a, f, ha, fn, rfl, rfl⟩ := image_finite_function_pull_l Z W e ei full hw hw' hm bij.1.1
  have read x y := image_entry_iff_l e ei full (KP.exists_pair k) W.1 x y f
  have bf : M.IsSetBijectionFromTo I f a X := by
    refine ⟨⟨fn, fun x y z xz yz => ei (bij.1.2 _ _ _ ((read x z).mp xz) ((read y z).mp yz))⟩, ?_⟩
    intro z hz
    obtain_dep ⟨x, hx, xz⟩ := bij.2 (e z) (mem.mpr hz)
    obtain_dep ⟨b, hb, rfl⟩ := (full a x).mp hx
    exact ⟨b, hb, (read b z).mpr xz⟩
  obtain_dep ⟨g, hg⟩ := (show M.Equinumerous I a X from ⟨f, bf⟩).symm Z I
  exact ⟨a, ha, g, hg.1⟩

end YesMetaZFC.Model.Forcing.Internal
