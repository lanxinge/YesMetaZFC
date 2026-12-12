import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTransitive
import YesMetaZFC.SetTheory.Collapse.TransitiveImage

/-! # 相对构造类中的规范壳与传递坍塌

规范壳和坍塌都在相对模型内从原输入构造。向外读取同一证书及唯一性，
得到原壳、原坍塌的载体及实际坍塌图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {S : M.Domain} (tr : M.TransitiveSet S)

local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "Nₛ" => la_model_l S K₀
include Z tr

theorem la_sw_hull_l {ω A β C L T H : M.Domain} (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (hA : La_d S A) (hT : La_d S T) (ord : Ra_order_value_d A β C L)
    (h : Ra_sw_hull_d k ω A C L T H) : La_d S H := by
  let W := la_model_zf_l S Z tr
  let K₁ := ZF.models_kpi_l W
  let l := ZF.modelsKP W
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K₀ tr
  obtain_dep ⟨w, hw₀, _⟩ := KPi.exists_omega_l K₁
  have ew := KP.kp_omega_image_eq_l l k e ei full hw₀ hw
  let A₀ : Nₛ.Domain := ⟨A, hA⟩
  let β₀ : Nₛ.Domain := ⟨β, la_ordinal_l S K₀ tr ob⟩
  let T₀ : Nₛ.Domain := ⟨T, hT⟩
  have ob₀ := (KP.kp_ord_image_l l k e ei full (a := β₀)).mpr ob
  obtain_dep ⟨C₀, L₀, ord₀⟩ := ra_order_value_exists_l K₁ A₀ β₀
  obtain ⟨eqC, eqL⟩ := ra_order_value_unique_l K₀ (ord₀.image_l e ei full) ord
  have sub : Nₛ.MemberSubset T₀ C₀ := by
    intro x hx
    change M.mem x.val (e C₀)
    rw [eqC]
    exact h.2.1.1 x.val (h.1 x.val hx)
  obtain_dep ⟨H₀, hH₀⟩ := ra_sw_hull_order_l W hw₀ ob₀ ord₀ sub
  have out := hH₀.transitive_image_l W Z e ei full hw₀ (ew.symm ▸ hw) ob₀ ord₀
  have out' : Ra_sw_hull_d k ω A C L T H₀.val := by
    simpa only [ew, eqC, eqL] using out
  exact out'.unique_l k h ▸ H₀.property

theorem la_mostowski_l {H X F : M.Domain} (hH : La_d S H)
    (tx : M.TransitiveSet X) (iso : Mc_iso_d H X F) : La_d S X ∧ La_d S F := by
  let W := la_model_zf_l S Z tr
  let l := ZF.modelsKP W
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K₀ tr
  let H₀ : Nₛ.Domain := ⟨H, hH⟩
  have ext : Mc_ext_d H₀ := by
    intro a ha b hb same
    apply ei (iso.source_ext_l k tx a.val ha b.val hb ?_)
    intro x hx
    exact same ⟨x, la_transitive_l S K₀ tr hH hx⟩ hx
  obtain_dep ⟨X₀, F₀, tr₀, f, _⟩ := mc_collapse_l (ZF.models_kpi_l W) ext
  have tx₀ : M.TransitiveSet X₀.val := by
    intro a ha b hb
    obtain_dep ⟨a₀, aX, rfl⟩ := (full X₀ a).mp ha
    obtain_dep ⟨b₀, ba, rfl⟩ := (full a₀ b).mp hb
    exact tr₀ a₀ aX b₀ ba
  obtain ⟨hx, hf⟩ := mc_map_unique_l K₀ (f.toMc_map_d.image_l l k e ei full) iso.toMc_map_d tx₀ tx
  exact ⟨hx ▸ X₀.property, hf ▸ F₀.property⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
