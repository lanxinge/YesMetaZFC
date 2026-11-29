import YesMetaZFC.SetTheory.Pmax.Closure.PowersetInner
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR

/-! # Pmax 泛型扩张中的地面 L(ℝ) 属于幂集生成的相对内模型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
local notation "LR" => InnerModel.Relative.lr_model_l Z
local notation "W" => InnerModel.Relative.lr_model_zf_l Z
local notation "k" => ZF.modelsKP W
local notation "K" => ZF.modelsKP ZE
local notation "I" => kp_pair_l K

/-- 由 HC 保持识别地面实数种子的规范像。 -/
private theorem cl_lpowerset_ground_seed_l {ω B₀ U : M.Domain} {w Ω : (LR).Domain} {j : (LR).Domain → E.Domain}
    {μ P S H : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, (LR).mem b a ∧ j b = y)
    (ew : w.val = ω) (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B₀) (tc : Tc_d B₀ U)
    (hw : E.IsOmega (j w)) (hΩ : E.IsHartogsNumber I (j Ω) (j w)) (hμ : E.IsHartogsNumber I μ (j Ω))
    (old : ∀ x, Hmem_d I (j Ω) x → ∃ a, j a = x)
    (seed : Tc_d P S) (layer : H_d I μ H) (hL : La_d S H) :
    ∃ b t : (LR).Domain, b.val = B₀ ∧ Baire_d I (j w) (j b) ∧ t.val = U ∧ La_d S (j t) := by
  let e : (LR).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have K₀ := ZF.models_kpi_l Z
  have hseed : Lr_seed_d Z ω B₀ U := ⟨baire,tc⟩
  have seedU := la_seed_l U K₀
  let t : (LR).Domain := ⟨U,(lr_iff_l Z hseed U).mpr seedU⟩
  let b : (LR).Domain := ⟨B₀,(lr_iff_l Z hseed B₀).mpr (la_transitive_l U K₀ tc.1 seedU tc.2.1)⟩
  have real (a : (LR).Domain) : Fn0_d w w a ↔ Fn0_d ω ω (e a) := by
    let ρ : Env LR 2 := ⟨Fin.cases w (fun _ => a),fun _ => a⟩
    have transport : Fn0_d w w a ↔ Fn0_d (e w) (e w) (e a) :=
      (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
        ((delta0_image_l e ei full (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 (image_env_l e ρ) ..))
    rw [show e w = ω from ew] at transport
    exact transport
  have real' (a : (LR).Domain) : Fn0_d w w a ↔ Fn0_d (j w) (j w) (j a) := by
    let ρ : Env LR 2 := ⟨Fin.cases w (fun _ => a),fun _ => a⟩
    exact (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l j ji jf (fn0_delta_l ..) ρ).trans (fn0_sat_l ZE.1 (image_env_l j ρ) ..))
  obtain ⟨C,hc⟩ := ZF.h_exists_l I ZE (hΩ.isCardinal ZE I)
  obtain ⟨i,idw⟩ := ZF.exists_identityBijection ZE I (j w)
  have wΩ := (hΩ.2 (j w) (hw.isOrdinal K)).mpr ⟨i,idw.1⟩
  have lim := co_hartogs_omega_limit_l K hw hΩ
  have wC := ZF.h_ordinal_l I ZE lim hc wΩ
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct ZE I (j w) (j w)
  have dC := ZF.h_product_limit_l ZE hw lim wΩ hc wC wC prod
  have eB : Baire_d I (j w) (j b) := ⟨hw,fun x => by
    constructor
    · intro hx
      obtain ⟨a,ab,rfl⟩ := (jf b x).mp hx
      have aB : M.mem (e a) B₀ := (full b (e a)).mpr ⟨a,ab,rfl⟩
      exact fn0_function_l K ((real' a).mp ((real a).mpr (fn0_of_function_l (ZF.modelsKP Z) ((baire.2 _).mp aB))))
    · intro hx
      have hf := fn0_of_function_l K hx
      obtain ⟨a,rfl⟩ := old x ((hc x).mp (ZF.h_subsets_l I ZE lim hc dC x (fun p hp => (prod p).mpr (hf.1 p hp))))
      have aB := (baire.2 (e a)).mpr (fn0_function_l (ZF.modelsKP Z) ((real a).mp ((real' a).mpr hf)))
      exact (jf b (j a)).mpr ⟨a,aB,rfl⟩⟩
  obtain ⟨f,idω⟩ := ZF.exists_identityBijection Z (kp_pair_l (ZF.modelsKP Z)) ω
  have shape := (rf_seed0_iff_l (ZF.modelsKP Z) (baire.1.transitive (ZF.modelsKP Z))
    (fun x hx => fn0_of_function_l (ZF.modelsKP Z) ((baire.2 x).mp hx)) ⟨f,(baire.2 f).mpr idω.1.1⟩).mpr tc
  let ρ : Env LR 3 := ⟨Fin.cases w (Fin.cases b (fun _ => t)),fun _ => w⟩
  have shapeV : Rf_seed0_d (e w) (e b) (e t) := (show e w = ω from ew).symm ▸ shape
  have inside := (delta0_image_l e ei full (rf_seed0_delta_l ..) ρ).mpr
    ((rf_seed0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr shapeV)
  have shapeE := (rf_seed0_sat_l ZE.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l j ji jf (rf_seed0_delta_l ..) ρ).mp inside)
  have tcE := (rf_seed0_iff_l K (hw.transitive K) (fun x hx => fn0_of_function_l K ((eB.2 x).mp hx))
    ⟨i,(eB.2 i).mpr idw.1.1⟩).mp shapeE
  exact ⟨b,t,rfl,eB,rfl,cl_lpowerset_real_seed_l ZE hw hΩ hμ seed layer hL eB tcE⟩

/-- 逐层运输以地面实数种子生成的相对构造。 -/
theorem cl_lpowerset_ground_l {ω B₀ U : M.Domain} {w Ω : (LR).Domain} {j : (LR).Domain → E.Domain}
    {μ P S H : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, (LR).mem b a ∧ j b = y)
    (ew : w.val = ω) (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B₀) (tc : Tc_d B₀ U)
    (hw : E.IsOmega (j w)) (hΩ : E.IsHartogsNumber I (j Ω) (j w)) (hμ : E.IsHartogsNumber I μ (j Ω))
    (old : ∀ x, Hmem_d I (j Ω) x → ∃ a, j a = x)
    (seed : Tc_d P S) (layer : H_d I μ H) (hL : La_d S H) :
    (∃ b : (LR).Domain, b.val = B₀ ∧ Baire_d I (j w) (j b)) ∧ (∀ a : (LR).Domain, La_d S (j a)) := by
  obtain ⟨b,t,eb,reals,et,tE⟩ := cl_lpowerset_ground_seed_l Z ZE ji jf ew baire tc hw hΩ hμ old seed layer hL
  refine ⟨⟨b,eb,reals⟩,?_⟩
  let e : (LR).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have K₀ := ZF.models_kpi_l Z
  have hseed : Lr_seed_d Z ω B₀ U := ⟨baire,tc⟩
  intro a
  obtain ⟨α,Y,lev,ay⟩ := (lr_iff_l Z hseed a.val).mp a.property
  let α₀ : (LR).Domain := ⟨α,lr_ordinal_l Z lev.1⟩
  obtain ⟨Y₀,ly⟩ := ja_value_exists_l (M := LR) t (ZF.models_kpi_l W) α₀
  have val := ja_value_image_l (M := LR) (N := M) Subtype.val ei full (S := t) (α := α₀) (Y := Y₀) ly
  rw [et] at val
  have eq : Y₀.val = Y := ja_value_unique_l (M := M) U K₀ (a := α) (X := Y₀.val) (Y := Y) val lev.2
  have ay₀ : (LR).mem a Y₀ := by
    change M.mem a.val Y₀.val
    rw [eq]
    exact ay
  let σ : Env LR 1 := ⟨fun _ => α₀,fun _ => α₀⟩
  have ord' := (KP.ord0_sat_l k σ .newest).mp ((delta0_image_l e ei full (KP.ord0_delta_l _) σ).mpr
    ((KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l e σ) .newest).mpr lev.1))
  have ordE := (KP.ord0_sat_l K (image_env_l j σ) .newest).mp
    ((delta0_image_l j ji jf (KP.ord0_delta_l _) σ).mp ((KP.ord0_sat_l k σ .newest).mpr ord'))
  have valE := ja_value_image_l (M := LR) (N := E) j ji jf (S := t) (α := α₀) (Y := Y₀) ly
  have aL : La_d (j t) (j a) := ⟨j α₀,j Y₀,⟨ordE,valE⟩,(image_member_l j ji jf).mpr ay₀⟩
  exact cl_la_nested_l ZE seed.1 tE aL

end YesMetaZFC.SetTheory.Pmax
