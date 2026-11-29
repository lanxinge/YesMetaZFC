import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealImage
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! # L(ℝ) 与母背景的共同第一不可数序数及遗传可数层 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "L" => InnerModel.Relative.lr_model_l Z
local notation "W" => InnerModel.Relative.lr_model_zf_l Z
local notation "J" => kp_pair_l (ZF.modelsKP W)

/-- L(ℝ) 的字面包含保持给定集合的全部成员。 -/
theorem lr_inclusion_full_l (a : (L).Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : (L).Domain, (L).mem b a ∧ b.val = y :=
  ⟨fun h => ⟨(⟨y,lr_transitive_l Z a.property h⟩ : (L).Domain),h,rfl⟩,
    fun ⟨_,h,eq⟩ => Eq.mp (congrArg (fun t => M.mem t a.val) eq) h⟩

/-- 同一第一不可数序数上的遗传可数性在 L(ℝ) 和母背景间逐对象一致。 -/
theorem lr_hc_agreement_l {ω Ω : M.Domain} (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) :
    ∃ (w k : (L).Domain), w.val = ω ∧ k.val = Ω ∧ (L).IsOmega w ∧ (L).IsHartogsNumber J k w ∧
      ∀ x, Hmem_d I Ω x ↔ ∃ y : (L).Domain, y.val = x ∧ Hmem_d J k y := by
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  obtain ⟨w,ow⟩ := ZF.exists_omega W
  have image : M.IsOmega (e w) := image_omega_l (hEN := Z.1) e ei ef W
    (fun _ => KP.mem_minimal_exists_d K) ow (fun t => KP.difference_exists_d K t (e w))
  have ew : e w = ω := Z.1.eq_of_same_members _ _ (fun t => ⟨image.2 ω hw.1 t,hw.2 (e w) image.1 t⟩)
  obtain ⟨z,_,zw⟩ := ow.1.1
  obtain ⟨B,baire⟩ := baire_exists_l I Z image
  have reals b (h : Fn0_d (e w) (e w) b) : ∃ a : (L).Domain, e a = b :=
    ⟨⟨b,lr_real_l Z baire ((baire.2 b).mpr (fn0_function_l K h))⟩,rfl⟩
  have inside {x} (h : Hmem_d I Ω x) : ∃ a : (L).Domain, e a = x :=
    kc_hmem_range_l W Z e ei ef image zw reals (ew.symm ▸ hΩ) h
  have card := hΩ.isCardinal Z I
  have wo : M.mem ω Ω := by
    obtain ⟨t,eq⟩ := ZF.exists_identityBijection Z I ω
    exact (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨t,eq.1⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card,ZF.exists_inclusionInjection Z I (hΩ.1.transitive.memberSubset wo)⟩
  obtain ⟨H,hH⟩ := ZF.h_exists_l I Z card
  have wH := ZF.h_ordinal_l I Z lim hH wo
  have injection {a b : (L).Domain} {f : M.Domain} (fa : Hmem_d I Ω f)
      (inj : M.IsSetInjectionFromTo I f (e a) (e b)) : (L).CardinalLessOrEqual J a b := by
    obtain ⟨f₀,rfl⟩ := inside fa
    let ρ : Env L 3 := ⟨fun i => [a,b,f₀].get i,fun _ => a⟩
    have old := (co_inj0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
      ((co_inj0_iff_l K).mpr inj)
    exact ⟨f₀,(co_inj0_iff_l (ZF.modelsKP W)).mp
      ((co_inj0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
        ((delta0_image_l e ei ef (co_inj0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mpr old))⟩
  let k : (L).Domain := ⟨Ω,lr_ordinal_l Z hΩ.1⟩
  have ko : (L).IsOrdinal k := image_ordinal_reflect_l e ei ef Z.1 hΩ.1
  have hartogs : (L).IsHartogsNumber J k w := by
    refine ⟨ko,fun a oa => ⟨?_,?_⟩⟩
    · intro ak
      have ak' : M.mem (e a) Ω := ak
      have oa' := hΩ.1.mem ak'
      obtain ⟨f,inj⟩ := (hΩ.2 (e a) oa').mp ak'
      have aH := ZF.h_ordinal_l I Z lim hH ak'
      exact injection ((hH f).mp (kq_function_hmem_l Z hw lim wo hH aH wH inj.1))
        (Eq.mp (congrArg (M.IsSetInjectionFromTo I f (e a)) ew.symm) inj)
    · rintro ⟨f,inj⟩
      have inM := image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) e ei ef inj
      have test : M.CardinalLessOrEqual I (e a) ω :=
        ⟨e f,Eq.mp (congrArg (M.IsSetInjectionFromTo I (e f) (e a)) ew) inM⟩
      exact (hΩ.2 (e a) (image_ordinal_l e ei ef W.1 (fun _ => KP.mem_minimal_exists_d K) oa)).mpr test
  refine ⟨w,k,ew,rfl,ow,hartogs,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨y,rfl⟩ := inside hx
    obtain ⟨T,μ,tc,μΩ,⟨f,inj⟩⟩ := hx
    obtain ⟨g,ig⟩ := (hΩ.2 μ (hΩ.1.mem μΩ)).mp μΩ
    obtain ⟨h,count⟩ := ZF.exists_compositionInjection Z I inj ig
    have TH := (hH T).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ v => v) wo ⟨h,count⟩)
    obtain ⟨A,rfl⟩ := inside ((hH T).mp TH)
    have size := injection ((hH h).mp (kq_function_hmem_l Z hw lim wo hH TH wH count.1))
      (Eq.mp (congrArg (M.IsSetInjectionFromTo I h (e A)) ew.symm) count)
    have tr : (L).TransitiveSet A := fun a aA b ba => tc.1 (e a) aA (e b) ba
    have wk : (L).mem w k := Eq.mp (congrArg (fun t => M.mem t Ω) ew.symm) wo
    exact ⟨y,rfl,ZF.hmem_of_transitive_l J W tr tc.2.1 wk size⟩
  · rintro ⟨y,rfl,T,μ,tc,μk,⟨f,inj⟩⟩
    exact ZF.hmem_of_transitive_l I Z (image_transitive_l e ef tc.1) tc.2.1 μk
      ⟨e f,image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) e ei ef inj⟩

end YesMetaZFC.SetTheory.Pmax
