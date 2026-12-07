import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals
import YesMetaZFC.SetTheory.Stationary.SingleTowerSeedCollapse
import YesMetaZFC.SetTheory.CumulativeOrdinalHeight
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 单 Woodin 塔的高度恰为原扩张和塔目标的第一不可数序数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
private set_predicate ct_hartogs_native_d / ct_hartogs_m (a w) in M using Z.1, (kp_pair_l (ZF.modelsKP Z)) satisfies ct_hartogs_native_sat_l :=
  ⟪Formula.satisfies_isOrdinal_iff(a) ∧
    (∀ x, Formula.satisfies_isOrdinal_iff(x) → (x ∈ a ↔ Formula.satisfies_cardinalLessOrEqual_iff(x, w)))⟫
end

private theorem ct_hartogs_sat_l (Z : M.Models ZF) {n} (ξ : Env M n) (a w : Term n) :
    Formula.satisfies ξ (ct_hartogs_m a w) ↔
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) (a.eval ξ) (w.eval ξ) := by
  simp only [ct_hartogs_m, Structure.IsHartogsNumber, Formula.satisfies_conj_iff,
    Formula.satisfies_isOrdinal_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l (ZF.modelsKP Z)) Z.1,
    Definitional.Term.eval_weaken]
  rfl

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 低于塔高的检查序数在同一目标中已有可数副本。反过来，塔高的可数枚举
    会被实际有界名字读取压到某个更低秩层。两边因此有相同的 Hartogs 序数。 -/
theorem ct_height_l {ω δ V P R : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a)) :
    let E := extension_l M Z P R P G
    let N := ft_structure_l Z order generic
    let ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
    let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order generic)
    ∀ (π : N.Domain → E.Domain), Function.Injective π →
      (∀ a y, E.mem y (π a) ↔ ∃ b, N.mem b a ∧ π b = y) →
      (∀ p, Ct_copy_d CM order generic e p (π p)) →
    ∀ {u : N.Domain}, Ft_image_d Z order generic ω u → π u = e ω →
      E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) (e δ) (e ω) ∧
      ∃ κ d, M.IsHartogsNumber I κ ω ∧ Ft_image_d Z order generic κ d ∧ π d = e δ ∧
        N.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZN)) d u := by
  let E := extension_l M Z P R P G
  let N := ft_structure_l Z order generic
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  let ref := Ct_carrier_d.refines_l I carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rank ref order generic)
  let J := kp_pair_l (ZF.modelsKP ZE)
  let K := kp_pair_l (ZF.modelsKP ZN)
  dsimp only
  intro π pi pf copies u iu eu
  have wd := woodin
  obtain_dep ⟨w,_,hw',wδ,reg,_,_,_⟩ := wd
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have ord := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z generic) reg.isCardinal.1
  have points a (ha : G a) : ∃ x, M.mem x a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := ref.valid a (generic.proper a ha).1
    exact stat.2.2.1
  have mem {a b : N.Domain} : E.mem (π a) (π b) ↔ N.mem a b :=
    image_member_l (M := N) (N := E) π pi pf
  have transport {a f : N.Domain} (fn : N.IsSetInjectionFromTo K f a u) :
      E.IsSetInjectionFromTo J (π f) (π a) (e ω) := by
    rw [← eu]
    exact image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) π pi pf fn
  have small {a : N.Domain} (ah : E.mem (π a) (e δ)) : N.CardinalLessOrEqual K a u := by
    obtain_dep ⟨α,hα,h⟩ := (ef δ (π a)).mp ah
    have oα := reg.isCardinal.1.mem hα
    obtain_dep ⟨s,B,F,v,_,_,be,iv,count,_,_⟩ :=
      ct_seed_collapse_l CM hw woodin rank carrier order generic e ei ef ground π pi pf copies
        (ZF.v_ordinal_mem_l I Z rank hα) oα.transitive
    have au := pi (h.symm.trans be.symm)
    have vu := (ft_image_eq_l Z order generic points iv iu).mpr rfl
    exact au ▸ vu ▸ count
  have big : ¬ E.CardinalLessOrEqual J (e δ) (e ω) := by
    rintro ⟨g,inj⟩
    obtain_dep ⟨f,ff,read⟩ := ZF.injection_retract_l J ZE inj (fun _ h => h)
      ((image_member_l e ei ef).mpr wδ)
    obtain_dep ⟨β,W,hβ,rW,bound⟩ := ct_named_bounded_l CM hw woodin rank carrier order generic e ei ef ground
      (ZF.v_ordinal_subset_l I Z rank) (fn0_of_function_l (ZF.modelsKP ZE) ff)
    obtain_dep ⟨n,nw,edge⟩ := inj.1.2.2 (e β) ((image_member_l e ei ef).mpr hβ)
    obtain ⟨k,_,rfl⟩ := (ef ω n).mp nw
    exact KP.mem_irrefl_d (ZF.modelsKP Z) β
      (KP.v_ordinal_height_l (ZF.modelsKP Z) rW (reg.isCardinal.1.mem hβ) (bound k β (read _ _ edge)))
  obtain_dep ⟨d,od,de⟩ := ct_ordinals_l CM hw woodin rank carrier order generic e ei ef ground π pi pf copies ord
  have height : E.IsHartogsNumber J (e δ) (e ω) := by
    refine ⟨ord,fun x ox => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (pf d x).mp (de.symm ▸ hx)
      obtain_dep ⟨f,fn⟩ := small hx
      exact ⟨π f,transport fn⟩
    · rintro ⟨f,fn⟩
      rcases ord.trichotomy ZE.1 ox (KP.difference_exists_d (ZF.modelsKP ZE))
          (KP.intersection_exists_d (ZF.modelsKP ZE) (e δ) x) with same | lt | gt
      · exact (big (ZE.1.eq_of_same_members _ _ same ▸ ⟨f,fn⟩)).elim
      · obtain_dep ⟨g,inc⟩ := ZF.exists_inclusionInjection ZE J (ox.transitive.memberSubset lt)
        exact (big (ZF.exists_compositionInjection ZE J inc fn)).elim
      · exact gt
  have hN : N.IsHartogsNumber K d u := by
    refine ⟨od,fun a oa => ⟨fun h => small (de ▸ mem.mpr h),?_⟩⟩
    rintro ⟨f,fn⟩
    have o := image_ordinal_l π pi pf ZN.1 (internal_foundation_l O Z generic) oa
    have h := (height.2 (π a) o).mpr ⟨π f,transport fn⟩
    exact mem.mp (de.symm ▸ h)
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I ω
  obtain_dep ⟨p,ip⟩ := ft_image_total_l Z order generic κ
  let φ := ct_hartogs_m (.bound (0 : Fin 2)) (.bound 1)
  let ξ : Env M 2 := ⟨Fin.cases κ (fun _ => ω),fun _ => κ⟩
  let η : Env N 2 := ⟨Fin.cases p (fun _ => u),fun _ => p⟩
  have hp : N.IsHartogsNumber K p u := (ct_hartogs_sat_l ZN η ..).mp
    ((ft_project_elementary_l CM hw rank ref order generic φ (ct_hartogs_m_freeClosed _ _ rfl rfl) ξ η
      (Fin.cases ip (fun _ => iu))).mpr ((ct_hartogs_sat_l Z ξ ..).mpr hκ))
  have pd := ZN.1.eq_of_same_members p d (fun x =>
    ⟨fun hx => (hN.2 x (hp.1.mem hx)).mpr ((hp.2 x (hp.1.mem hx)).mp hx),
      fun hx => (hp.2 x (hN.1.mem hx)).mpr ((hN.2 x (hN.1.mem hx)).mp hx)⟩)
  exact_pack ⟨height,κ,d,hκ,pd ▸ ip,de,hN⟩

end YesMetaZFC.SetTheory.Stationary
