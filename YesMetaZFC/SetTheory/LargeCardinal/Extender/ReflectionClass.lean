import YesMetaZFC.SetTheory.InnerModel.WoodinClass
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionWoodin
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel

/-! # 在内模型中取得外部有效的反射反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e P b δ A t h F u w C s W N : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在传递内模型里运行二择。失败时只把那一项关系送出。
即使在外部把高度奇异化，内部给出的失败仍然有效。 -/
theoremₛ Ek_tower_d.inner_l {P : Structure.{u}} (cm : P.Models ZFC)
    (e : P.Domain → M.Domain) (inner : Im_class_d (N := P) Z e)
    (tower : Ek_tower_d ω δ C) (c : P.Domain) (ec : e c = C) :
    Im_woodin_d Z ∨ ∃ A : P.Domain, (∀ t, M.mem t (e A) → Eg_tuple_d ω δ t) ∧
      ¬ Ek_check_d ω δ C (e A) := by
  have im := inner.inner_l
  have W := ZFC.models_zf_l cm
  have l := ZF.modelsKP W
  haveₛ⟨w,hw,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l W)
  have ew := KP.kp_omega_image_eq_l l k e im.inj im.full hw tower.omega
  haveₛ⟨b,eb⟩ := im.ord _ tower.limit.1
  subst ω δ C
  have core := tower.preimage_l l k e im.inj im.full hw
  rcases core.woodin_l cm with ⟨A,words,no⟩ | wd
  · refine .inr ⟨A,?_,fun h => no (h.preimage_l l Z e im.inj im.full tower.omega
      tower.transitive (tower.closed_l k))⟩
    intro t ta
    haveₛ⟨s,sa,rfl⟩ := (im.full _ _).mp ta
    transferₛ from (words _ sa) via e using [im.inj,im.full,eg_tuple_delta_l]
  exact .inl ⟨P,e,cm,inner,b,wd⟩

/-- 对任意已含 C 的集合谓词并类取反例，没有将 C 本身当作能自动读出
所有成员的谓词。 -/
theoremₛ Ek_tower_d.jensen_l (tower : Ek_tower_d ω δ C) (hc : Ja_member_d F C) :
    Im_woodin_d Z ∨ ∃ A, Ja_member_d F A ∧ (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧
      ¬ Ek_check_d ω δ C A := by
  rcases tower.inner_l Z (ja_model_zfc_l Z F) Subtype.val (ja_class_l Z F) ⟨C,hc⟩ rfl
    with wd | ⟨A,words,no⟩
  · exact .inl wd
  exact .inr ⟨A.val,A.property,words,no⟩

end YesMetaZFC.SetTheory.LargeCardinal
