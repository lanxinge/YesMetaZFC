import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.PlusObstruction
import YesMetaZFC.Model.SetTheory.Images.Semiscale
import YesMetaZFC.SetTheory.InnerModel.Relative.LarChoice
open scoped YesMetaZFC.Tactic.Slim

/-! # 将加强决定性的反例收缩到半尺度比较表

若原模型有反例，则选出的 X 有共同坍缩树，并且任何含 A 的同类
相对模型都不能同时包含 X 及其补集的两份半尺度比较表。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.models_kpi_l Z

theoremₛ nm_scale_obstruction_l {ω η κ B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (reg : Rp_regular_d Z ω η B A)
    (failure : ¬ (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus) :
    ∃ X, Tc_low_d I ω η κ B X ∧ ∀ F P, Tc_each_d I ω η B F → Lar_tc_d F B P → La_d P A →
      ∀ Q Q', La_d P Q → La_d P Q' → Ss_scale_d I true ω B X Q → Ss_scale_d I false ω B X Q' → False := by
  obtain ⟨S,seed⟩ := lar_tc_exists_l Z A B
  obtain ⟨X,hx,trees,no⟩ := nm_plus_obstruction_l z seq bound meas reg seed failure
  refine ⟨X,trees,?_⟩
  intro F P cover p ha Q Q' hq hq' pos neg
  let D := la_model_l P K
  have zd := la_model_zf_l P Z p.1
  have native : Lar_seed_d Z ω F B P := ⟨reg.baire,p⟩
  obtain ⟨w,u,b,s,ew,_,eb,_,inside,_⟩ := lar_native_l Z native
  have hb : La_d P B := eb ▸ b.property
  let x : D.Domain := ⟨X,lar_inclusion_l Z reg.sub seed p.1 ha hb hx⟩
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef := la_full_l P K p.1
  have ew' : e w = ω := ew
  have eb' : e b = B := eb
  have sub : D.MemberSubset x b := (image_subset_iff_l e ei ef).mp (eb'.symm ▸ trees.1)
  have ad := wd_tc_lar_ad_l z seq bound meas reg.baire cover
  rw [lar_model_eq_l Z native] at ad
  have dc := lar_native_dc_l Z z native cover.1 w inside.1.1
  obtain ⟨L,V,frame⟩ := adp_base_l zd inside.1
  apply no F P cover p ha b x eb rfl
  refine ⟨w,L,V,frame,ss_plus_l zd frame ((ad_axiom_sat_l (ZF.modelsKP zd)).mp ad) dc sub
    (P := ⟨Q,hq⟩) (P' := ⟨Q',hq'⟩) ?_ ?_⟩
  · exact Ss_scale_d.pull_l zd Z e ei ef inside.1 (ew'.symm ▸ eb'.symm ▸ pos)
  · exact Ss_scale_d.pull_l zd Z e ei ef inside.1 (ew'.symm ▸ eb'.symm ▸ neg)

end YesMetaZFC.SetTheory.LargeCardinal
