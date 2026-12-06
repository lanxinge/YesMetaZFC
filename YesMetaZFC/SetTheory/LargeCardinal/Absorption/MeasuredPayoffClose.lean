import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredPayoffSafe
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffImage
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthImage

/-! # 在越界的正规迭代末模型中识别原反例收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 末阶段保留的实数迹与越界高度识别原收益，实际赢策经规范编号回传。 -/
theorem nm_payoff_close_l {Ω P γ ℓ c X R H₀ : M.Domain} {y : Fin 18 → M.Domain}
    (hw : M.IsOmega Ω) (tp : M.TransitiveSet P) (owned : ∀ j, M.mem (y j) P) (ey : y 0 = Ω)
    (height : Oh_bound_d P γ) (γℓ : M.mem γ ℓ) (high : M.MemberSubset ℓ X) (ol : M.IsOrdinal ℓ)
    (seed₀ : Tc_d (y 2) (y 1)) (finite : Fseq_space_d I Ω Ω (y 3))
    (data : Jp_counter_d lr_payoff_m y) (number : Gs_number_d I Ω (y 3) (y 7))
    (no : ¬ Gs_det_d Ω (y 2) (y 3) (y 7) (y 8) (y 6))
    (model : Smem_d I c X R) (tx : M.TransitiveSet X) (cert : Zc_model_d I Ω c X R)
    (ρ : Env (smdl_structure_l I (R := R) model.1.2.1) 9)
    (ew : (ρ.bound 0).val = Ω) (ea : (ρ.bound 6).val = y 4)
    (clock : (smdl_structure_l I (R := R) model.1.2.1).IsOmega (ρ.bound 0))
    (safe : Formula.satisfies ρ (nm_payoff_safe_m lr_payoff_m))
    (fa : (smdl_structure_l I (R := R) model.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4))
    (product : Fp_product_d (ZFC.models_zf_l (cert.native_l I Z hw)) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (name : Rp_name_d (ZFC.models_zf_l (cert.native_l I Z hw)) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 5))
    (binary : Bc_binary_d (ρ.bound 0) (ρ.bound 6))
    (empty : ∀ x, ¬ (smdl_structure_l I (R := R) model.1.2.1).mem x (ρ.bound 7))
    (first : Entry_d (smdl_structure_l I (R := R) model.1.2.1) (ρ.bound 7) (ρ.bound 8) (ρ.bound 1))
    (generic : Gset_d (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 2).val X H₀)
    (same : ∀ r, Rp_bg_d Z model (ZFC.models_zf_l (cert.native_l I Z hw))
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 3) H₀ r ↔ M.mem r (y 2)) : False := by
  let N := smdl_structure_l I (R := R) model.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let w := ρ.bound 0
  let Q := ρ.bound 2
  let U := ρ.bound 3
  let H : N.Domain → Prop := fun p => M.mem p.val H₀
  have g : Generic_d N Q U Q H := ((model.generic_code_l I Z.1 tx (ZF.modelsKP native) Q U Q H₀).mp generic).2
  let E := extension_l N native Q U Q H
  have hE := preserves_zf_l (product.order_l native) native g
  obtain ⟨B,value,members⟩ := name.value_l native clock fa product g
  obtain ⟨S,tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP hE)) hE B
  let D := la_model_l S (ZF.models_kpi_l hE)
  have hD := la_model_zf_l S hE tc.1
  obtain ⟨k,ground,w',b,s,T,a,ww,bb,ss,aa,seed,finite',determined⟩ :=
    nm_payoff_derived_l native lr_payoff_closed_l ρ safe clock fa product name binary empty first g value tc
  obtain ⟨_,f,_,_,fi,ff,fixed,_⟩ := bg_extension_l Z model tx native (product.order_l native) generic
  have fw : f (k w) = Ω := (fixed w (k w) (ground w)).trans ew
  have realSet : f B = y 2 := Z.1.eq_of_same_members _ _ (fun r =>
    (name.background_image_l Z model tx native clock fa product generic value f fi ff fixed r).trans (same r))
  have functions t (ht : E.mem t B) : Fn0_d (k w) (k w) t :=
    ((members t).mp ht).function_l native clock fa product g k ground
  have wt : E.TransitiveSet (k w) := by
    intro u hu v hv
    apply (image_member_l f fi ff).mp
    have hu' := (image_member_l f fi ff).mpr hu
    rw [fw] at hu'
    exact fw.symm ▸ hw.transitive (ZF.modelsKP Z) (f u) hu' (f v) ((image_member_l f fi ff).mpr hv)
  have ha := name.ground_real_l native clock fa product g k ground value binary.1
  have seedImage := real_tc_image_l (ZF.modelsKP hE) Z.1 f fi ff wt functions ⟨k (ρ.bound 6),ha⟩ tc
  rw [realSet] at seedImage
  have seedEq : f S = y 1 := tc_unique_l Z.1 seedImage seed₀
  let e : D.Domain → M.Domain := fun t => f t.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext (fi eq)
  have ef : ∀ t x, M.mem x (e t) ↔ ∃ u, D.mem u t ∧ e u = x := by
    intro t x
    constructor
    · intro hx
      obtain ⟨u,hu,ux⟩ := (ff t.val x).mp hx
      exact ⟨⟨u,la_transitive_l S (ZF.models_kpi_l hE) tc.1 t.property hu⟩,hu,ux⟩
    · rintro ⟨u,hu,ux⟩
      exact (ff t.val x).mpr ⟨u.val,hu,ux⟩
  have eω : e w' = Ω := (congrArg f ww).trans fw
  have eb : e b = y 2 := (congrArg f bb).trans realSet
  have es : e s = y 1 := (congrArg f ss).trans seedEq
  have ep : e a = y 4 := (congrArg f aa).trans ((fixed (ρ.bound 6) (k (ρ.bound 6)) (ground (ρ.bound 6))).trans ea)
  have lift {α : M.Domain} (hα : M.mem α P) (oα : M.IsOrdinal α) :
      ∃ t : D.Domain, D.IsOrdinal t ∧ e t = α := by
    let u : N.Domain := ⟨α,high α (ol.transitive γ γℓ α (height.bound α hα oα))⟩
    have fu : f (k u) = α := fixed u (k u) (ground u)
    have ofu : M.IsOrdinal (f (k u)) := fu.symm ▸ oα
    let ρ : Env E 1 := ⟨fun _ => k u,fun _ => k u⟩
    have ou : E.IsOrdinal (k u) := (KP.ord0_sat_l (ZF.modelsKP hE) ρ .newest).mp
      ((delta0_image_l f fi ff (KP.ord0_delta_l .newest) ρ).mpr
        ((KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l f ρ) .newest).mpr ofu))
    let t : D.Domain := ⟨k u,la_ordinal_l S (ZF.models_kpi_l hE) tc.1 ou⟩
    let η : Env D 1 := ⟨fun _ => t,fun _ => t⟩
    have ot : D.IsOrdinal t := (KP.ord0_sat_l (ZF.modelsKP hD) η .newest).mp
      ((la_model_delta_l S (ZF.models_kpi_l hE) tc.1 (KP.ord0_delta_l .newest) η).mpr
        ((KP.ord0_sat_l (ZF.modelsKP hE) (image_env_l (M := D) (N := E) Subtype.val η) .newest).mpr ou))
    exact ⟨t,ot,fu⟩
  obtain ⟨square,cert₀,_,_,row,_,_⟩ := data.check
  obtain ⟨p,hp,α,hα,q,hq,V,hV,pair,pc,αV,hB,hparam,hindex,define⟩ := row
  have code := ((square.codes_l Z α q (y 5)).mpr ⟨p,hp,pair,pc⟩).1
  have layer : Ja_d (y 1) α V := ⟨square.1.mem hα,(rc_value_sat_l Z.1 ..).mpr (cert₀.value_l αV)⟩
  obtain ⟨α',oα,eα⟩ := lift (tp (y 11) (owned 11) α hα) (square.1.mem hα)
  obtain ⟨q',oq,eq⟩ := lift (tp (y 11) (owned 11) q hq) (square.1.mem hq)
  have code' : Oc_pair_d I (e α') (e q') (y 5) := by simpa only [eα,eq] using code
  have layer' : Ja_d (e s) (e α') V := by simpa only [es,eα] using layer
  obtain ⟨c',A',present,_,eA⟩ := jp_pull_l hD Z e ei ef lr_payoff_closed_l oα oq code' layer'
    (eb.symm ▸ hB) (ep.symm ▸ hparam) (eq.symm ▸ hindex) (by simpa only [eb,ep,eq] using define)
  have parity : Gs_parity_d Ω (y 8) := ey ▸ data.base.2.2
  have win := det_canonical_image_l hD Z e ei ef seed.1 finite' (eω.symm ▸ hw)
    (eω.symm ▸ finite) (eω.symm ▸ number) (eω.symm ▸ parity) (determined c' A' present)
  apply no
  simpa only [eω,eb,eA] using win

end YesMetaZFC.SetTheory.LargeCardinal
