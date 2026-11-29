import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullAbsolute
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNiceSet
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence

/-! # 坏壳目录在源秩层泛型扩张中的精确读值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际限制扩张的值域是外层的遗传小集合。旧集合的所有外层子集都能回拉。 -/
theorem co_bad_rank_generic_l {ω χ W B R z b : M.Domain} (hw : M.IsOmega ω)
    (wχ : M.mem ω χ) (rχ : M.IsRegularCardinal I χ) (hered : H_d I χ W)
    (trans : M.TransitiveSet W) (nn : Nonempty {x // M.mem x W})
    (ZW : (rt_model_l W nn).Models ZF) (bW : M.mem B W) (rW : M.mem R W) (zW : M.mem z W)
    (O : Cond_order_d M B R z) {G : M.Domain → Prop}
    (g : Generic_d M B R z G) (bg : G b) :
    let N := rt_model_l W nn
    let B₀ : N.Domain := ⟨B,bW⟩
    let R₀ : N.Domain := ⟨R,rW⟩
    let z₀ : N.Domain := ⟨z,zW⟩
    let G₀ : N.Domain → Prop := fun x => G x.val
    let F := extension_l N ZW B₀ R₀ z₀ G₀
    let E := extension_l M Z B R z G
    ∃ O₀ : Cond_order_d N B₀ R₀ z₀, ∃ g₀ : Generic_d N B₀ R₀ z₀ G₀,
      ∃ j : F.Domain → E.Domain, ∃ w : E.Domain,
        E.IsOmega w ∧ (∀ t, Check_d M b ω t → Qval_d M B R z G t w) ∧
        (∀ a, j a = w → F.IsOmega a) ∧
        (∀ a, Name_d M B a.val → ∀ y, Qval_d N B₀ R₀ z₀ G₀ a y →
          Qval_d M B R z G a.val (j y)) ∧
        ∀ a k H A D, j a = w →
          (Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O₀ ZW g₀))) a k H A D ↔
           Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j a) (j k) (j H) (j A) (j D)) := by
  intro N B₀ R₀ z₀ G₀ F E
  obtain ⟨O₀,g₀,j,inj,_,full,ran,_,vals⟩ := rt_extension_embed_l Z O g trans nn ZW bW rW zW
  let ZF₀ := preserves_zf_l O₀ ZW g₀
  let ZE := preserves_zf_l O Z g
  obtain ⟨e,hv,he,hi⟩ := check_map_l O Z g bg
  obtain ⟨H₀,hH₀⟩ := ng_set_l O Z g W
  have ⟨reg,hH⟩ := h_generic_l O CM g hw rχ wχ hered bW bg e hi he hv hH₀
  have powers : ∀ a x, E.MemberSubset x (j a) → ∃ y, j y = x := fun a x sub =>
    (ran x).mpr ((hH₀ x).mp (ZF.h_subsets_l _ ZE reg.isLimitOrdinal hH
      ((hH₀ (j a)).mpr ((ran (j a)).mp ⟨a,rfl⟩)) x sub))
  have imageω {a : F.Domain} (wa : F.IsOmega a) : E.IsOmega (j a) :=
    image_omega_l (hEN := ZE.1) j inj full ZF₀ (internal_foundation_l O Z g) wa
      (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (j a))
  have ew : E.IsOmega (e ω) :=
    image_omega_l (hEN := ZE.1) e hi he Z (internal_foundation_l O Z g) hw
      (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  obtain ⟨v,vω⟩ := ZF.exists_omega ZF₀
  have ve : j v = e ω := ZE.1.eq_of_same_members _ _ (fun x =>
    ⟨(imageω vω).2 (e ω) ew.1 x,ew.2 (j v) (imageω vω).1 x⟩)
  have omega a (ha : j a = e ω) : F.IsOmega a := (inj (ha.trans ve.symm)).symm ▸ vω
  exact ⟨O₀,g₀,j,e ω,ew,hv ω,omega,vals,fun a k H A D ha =>
    co_bad_catalog_image_iff_l ZF₀ ZE j inj full powers (omega a ha) (ha.symm ▸ ew)⟩

end YesMetaZFC.SetTheory.Pmax
