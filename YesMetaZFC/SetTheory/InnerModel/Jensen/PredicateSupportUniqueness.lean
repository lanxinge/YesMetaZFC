import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 第一归约向下延拓的唯一性

两份延拓的原生名字使用同一低层的有限支持。比较在公共目标中由同一个名字
给出的取值，再对相同的像应用传递坍塌的唯一性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ ra_r1_gen_range_sub_l (Z : M.Models ZF)
    {ω ρ B j A α C c R p A₁ b₁ Y₁ e₁ R₁ u₁ g₁ A₂ Y₂ e₂ R₂ u₂ g₂ x x'}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ B) (cl : Rd_closed_d B)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hc : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j B C)
    (ob₁ : M.IsOrdinal b₁) (h₁ : Ja_value_d A₁ b₁ Y₁)
    (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) e₁ Y₁ A₁ R₁)
    (s₂ : Spred_d (kp_pair_l (ZF.modelsKP Z)) e₂ Y₂ A₂ R₂)
    (f₁ : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e₁ R₁ c R g₁ s₁.1 hc.1)
    (f₂ : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e₂ R₂ c R g₂ s₂.1 hc.1)
    (ext₁ : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y g₁)
    (ext₂ : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y g₂)
    (p₁ : Rd_entry_d u₁ p g₁) (p₂ : Rd_entry_d u₂ p g₂)
    (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e₁ Y₁ ρ u₁) (xx : Rd_entry_d x x' g₁) :
    ∃ y, Rd_entry_d y x' g₂ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have low₁ a (ar : M.mem a ρ) := (fn.2.2 a (low a ar)).elim fun b hb =>
    f₁.inject.1.input_mem_of_pairMember (ext₁ a b hb.2)
  obtain_dep ⟨γ,L,og,hL⟩ := ja_order_rep_l Z oa hC
  obtain_dep ⟨γ₁,L₁,og₁,hL₁⟩ := ja_order_rep_l Z ob₁ h₁
  obtain_dep ⟨P,_,fin,pr,hx⟩ := gen.name_l Z hw ob₁ h₁ s₁ og₁ hL₁ lim low₁
    (by chaseₛ) (f₁.inject.1.input_mem_of_pairMember xx)
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  have pB := rd_finite_mem_l Z hw cl (low z (ra_limit_omega_l Z hw lim z zw)) fin (fun a ha => low a (pr a ha))
  chaseₛ [fn] at P as ⟨P',p'C,pp⟩
  have pp₁ := ext₁ P P' pp
  have pp₂ := ext₂ P P' pp
  let v₁ : {y // M.mem y Y₁} := ⟨u₁,by chaseₛ⟩
  let v₂ : {y // M.mem y Y₂} := ⟨u₂,by chaseₛ⟩
  let v : {y // M.mem y C} := ⟨p,by chaseₛ⟩
  let η₁ : Env (smdl_structure_l I (R := R₁) s₁.1.2.1) 2 :=
    envₛ[⟨P,f₁.inject.1.input_mem_of_pairMember pp₁⟩, v₁]
  let η₂ : Env (smdl_structure_l I (R := R₂) s₂.1.2.1) 2 :=
    envₛ[⟨P,f₂.inject.1.input_mem_of_pairMember pp₂⟩, v₂]
  let η : Env (smdl_structure_l I (R := R) hc.1.2.1) 2 := envₛ[⟨P',p'C⟩, v]
  let x₁ : {y // M.mem y Y₁} := ⟨x,by chaseₛ⟩
  let x₀ : {y // M.mem y C} := ⟨x',by chaseₛ⟩
  have hs₁ := (fillₛ pr_nv_point_read_l via [η₁.push x₁]).mpr hx
  have sat := f₁.sigma1_forward_l I pr_nv_point_sigma1_l pr_nv_point_closed_l (η₁.push x₁) (η.push x₀)
    (by rowₛ) hs₁
  have ex := f₂.source (.existsE pr_nv_point_m) pr_nv_point_closed_l (.existsE pr_nv_point_sigma1_l) η₂ η (by rowₛ)
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff] at ex
  obtainₛ y from ex.mpr ⟨x₀,sat⟩
  chaseₛ [f₂.inject, y.property] at y.val as ⟨y',y'C,yy⟩
  have sy' := (f₂.source pr_nv_point_m pr_nv_point_closed_l pr_nv_point_sigma1_l (η₂.push y) (η.push ⟨y',y'C⟩)
    (by rowₛ)).mp hy
  have hy' := (fillₛ pr_nv_point_read_l via [η.push ⟨y',y'C⟩]).mp sy'
  have hx' := (fillₛ pr_nv_point_read_l via [η.push x₀]).mp sat
  have eq : y' = x' := hy'.unique_l Z hw (ra_order_coherence_l K og hL).2.1 hx'
  balance via []

/-- 同一低层嵌入和同一目标参数唯一确定满足生成条件的 Σ₁ 延拓。 -/
theoremₛ ra_r1_extension_unique_l (Z)
    {ω ρ B j A α C c R p A₁ b₁ Y₁ e₁ R₁ u₁ g₁ A₂ b₂ Y₂ e₂ R₂ u₂ g₂}
    (hw lim low cl oa hC hc fn ob₁ h₁)
    (ob₂ : M.IsOrdinal b₂) (h₂ : Ja_value_d A₂ b₂ Y₂)
    (s₁ s₂)
    (f₁ : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e₁ R₁ c R g₁ s₁.1 hc.1)
    (f₂ ext₁ ext₂ p₁ p₂)
    (gen₁ : Ra_r1_gen_d (ZF.modelsKP Z) ω e₁ Y₁ ρ u₁)
    (gen₂ : Ra_r1_gen_d (ZF.modelsKP Z) ω e₂ Y₂ ρ u₂) :
    Y₁ = Y₂ ∧ A₁ = A₂ ∧ g₁ = g₂ ∧ u₁ = u₂ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have a := f₁.s0_l I
  have b := f₂.s0_l I
  obtain_dep ⟨D₁,F₁,ran₁,iso₁,read₁⟩ := a.range_collapse_l Z s₁ hc
  obtain_dep ⟨D₂,F₂,ran₂,iso₂,read₂⟩ := b.range_collapse_l Z s₂ hc
  have same x : (∃ y, Rd_entry_d y x g₁) ↔ ∃ y, Rd_entry_d y x g₂ := by
    constructor
    · rintro ⟨_,hx⟩
      balance [ra_r1_gen_range_sub_l]
    · rintro ⟨_,hx⟩
      balance [ra_r1_gen_range_sub_l]
  have eq : D₁ = D₂ := Z.1.eq_of_same_members D₁ D₂ (fun x => (ran₁ x).trans ((same x).trans (ran₂ x).symm))
  subst D₂
  obtain ⟨eqY,eqF⟩ := mc_map_unique_l K iso₁.toMc_map_d iso₂.toMc_map_d (ja_value_trans_l K h₁) (ja_value_trans_l K h₂)
  have edges x y : Rd_entry_d x y g₁ ↔ Rd_entry_d x y g₂ := (read₁ x y).symm.trans (eqF.symm ▸ read₂ x y)
  have eqA : A₁ = A₂ := Z.1.eq_of_same_members A₁ A₂ fun x => by
    have marks (xY : M.mem x Y₁) : M.mem x A₁ ↔ M.mem x A₂ := by
      chaseₛ [a.inject] at x as ⟨y,_,xy⟩
      exact (a.pred_l k s₁ hc xy).trans (b.pred_l k s₂ hc ((edges x y).mp xy)).symm
    balance [s₁.2.1, eqY.symm, s₂.2.1]
  chaseₛ

end YesMetaZFC.SetTheory.InnerModel
