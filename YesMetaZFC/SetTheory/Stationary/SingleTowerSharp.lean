import YesMetaZFC.SetTheory.Stationary.SingleTowerReals
import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.SetTheory.Stationary.CountableSharpShortSyntax

/-! # 好壳反证中短层 sharp 的初等运输 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Ideal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

private set_predicate ct_sharp_family_native_d / ct_sharp_family_m (ω B μ κ D) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) satisfies ct_sharp_family_native_sat_l :=
  ⟪∀ δ ∈ κ,
    ω ∈ δ → Formula.satisfies_isRegularCardinal_iff(δ) →
    μ ∈ δ → cr_sharp_club_sat_l(ω, B, δ, D)⟫

end

private theorem ct_sharp_family_sat_l (Z : M.Models ZF) {n} (ρ : Env M n) (ω B μ κ D : Term n) :
    Formula.satisfies ρ (ct_sharp_family_m ω B μ κ D) ↔
      ∀ δ, M.mem δ (κ.eval ρ) → M.mem (ω.eval ρ) δ →
        M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) δ → M.mem (μ.eval ρ) δ →
        Cr_sharp_club_d Z (ω.eval ρ) (B.eval ρ) δ (D.eval ρ) := by
  simp only [ct_sharp_family_m,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_isRegularCardinal_iff (kp_pair_l (ZF.modelsKP Z)) Z.1,
    cr_sharp_club_sat_l Z,Definitional.Term.eval_weaken]
  rfl

variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 先由地面测度选定实数 sharp。将它的塔像放到指定检查高度，
    由塔扩张的精确实数集和序数界读取短层证书。 -/
theorem ct_sharp_compare_l {ω δ V P R θ W α ν m : M.Domain} (hw : M.IsOmega ω)
    (std : Omega_std_d ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (δθ : M.mem δ θ) (rW : V_d I θ W) (wθ : M.mem ω θ)
    (regθ : M.IsRegularCardinal I θ) (strongθ : M.IsStrongLimitCardinal I θ)
    (θα : M.mem θ α) (regα : M.IsRegularCardinal I α)
    (να : M.mem ν α) (sizeW : M.CardinalLessOrEqual I W ν)
    (αm : M.mem α m) (meas : Measurable_d I m) :
    ∃ B D, Baire_d I ω B ∧ Cr_sharp_club_d Z ω B α D ∧
    ∀ (G : M.Domain → Prop) (generic : Generic_d M P R P G),
    let E := extension_l M Z P R P G
    let N := ft_structure_l Z order generic
    let ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ π : N.Domain → E.Domain, Function.Injective π ∧
        (∀ a y, E.mem y (π a) ↔ ∃ b, N.mem b a ∧ π b = y) ∧
        (∀ p, Ct_copy_d zC order generic e p (π p)) ∧
        ∃ D₀ : N.Domain, ∃ B₁ : E.Domain, Ft_image_d Z order generic D D₀ ∧
          Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) B₁ ∧
          Cr_sharp_club_d ZE (e ω) B₁ (e α) (π D₀) := by
  obtain_dep ⟨B,bs⟩ := baire_exists_l I Z hw
  have bW := ZF.v_function_space_mem_l I Z rW regθ.isLimitOrdinal
    (ZF.v_ordinal_mem_l I Z rW wθ) (fun _ h => h) bs.2
  obtain_dep ⟨μ,μθ,small⟩ := ZFC.inaccessible_member_small_l zC hw wθ regθ strongθ rW bW
  have wα := regα.isCardinal.1.transitive θ θα ω wθ
  have μα := regα.isCardinal.1.transitive θ θα μ μθ
  obtain_dep ⟨t,tc⟩ := ZF.tc_exists_l I Z B
  have base x (_ : La_d t x) : Fn0_d ω ω x ↔ M.mem x B :=
    ⟨fun h => (bs.2 x).mpr (fn0_function_l (ZF.modelsKP Z) h),
      fun h => fn0_of_function_l (ZF.modelsKP Z) ((bs.2 x).mp h)⟩
  obtain_dep ⟨D,_,family⟩ := cr_measured_sharp_family_l zC hw std tc base meas
    (meas.1.1.transitive α αm μ μα) small
  refine ⟨B,D,bs,(family α αm wα regα μα).1,?_⟩
  intro G generic
  let E := extension_l M Z P R P G
  let N := ft_structure_l Z order generic
  let O := ct_order_l Z carrier order
  let CE := preserves_zfc_l O zC generic
  let ZE := ZFC.models_zf_l CE
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
  let L := kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨a,ga⟩ := generic.inhabited
  obtain_dep ⟨e,ck,ef,ei⟩ := check_map_l O Z generic ga
  have ground x := (gval_check_map_l O Z generic ga e ck x (e x)).mpr rfl
  obtain_dep ⟨π,pi,pf,copies,u,iu,ωN,uE,_,_,B₀,B₁,b₀,b₁,real⟩ :=
    ct_reals_l zC hw woodin rank carrier order generic e ei ef ground
  obtain_dep ⟨v,iv⟩ := ft_image_total_l Z order generic B
  obtain_dep ⟨s,is⟩ := ft_image_total_l Z order generic μ
  obtain_dep ⟨l,il⟩ := ft_image_total_l Z order generic m
  obtain ⟨D₀,iD⟩ := ft_image_total_l Z order generic D
  let φ := baire_m (𝒞 := kpair_convention_l) (.bound (0 : Fin 2)) (.bound 1)
  let σ : Env M 2 := ⟨Fin.cases ω (fun _ => B),fun _ => ω⟩
  let τ : Env N 2 := ⟨Fin.cases u (fun _ => v),fun _ => u⟩
  have nv : Baire_d L u v := (baire_sat_l L ZN.1 τ ..).mp
    ((ft_project_elementary_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic
      φ (baire_free_l _ _ rfl rfl) σ τ (Fin.cases iu (fun _ => iv))).mpr ((baire_sat_l I Z.1 σ ..).mpr bs))
  have ev := baire_unique_l L ZN.1 nv (⟨ωN,b₀⟩ : Baire_d L u B₀)
  subst v
  obtain_dep ⟨eReg,below⟩ := ct_rank_height_bound_l zC hw woodin rank carrier order generic e ei ef ground
    π pi pf copies δθ regθ rW wα regα να sizeW
  obtain_dep ⟨h,_,hE⟩ := ct_ordinals_l zC hw woodin rank carrier order generic e ei ef ground
    π pi pf copies eReg.isCardinal.1
  have regH := image_regular_down_l ZN ZE π pi pf (hE.symm ▸ eReg)
  have em {a b : N.Domain} : E.mem (π a) (π b) ↔ N.mem a b := image_member_l π pi pf
  have esk := below μ μθ s is
  have sh : N.mem s h := em.mp (hE.symm ▸ esk)
  have uh : N.mem u h := em.mp (uE.symm ▸ hE.symm ▸ (image_member_l e ei ef).mpr wα)
  obtain_dep ⟨_,_,bound⟩ := ct_ordinal_dominates_l zC hw woodin rank carrier order generic
    e ei ef ground π pi pf copies meas.1.1 il
  have hl : N.mem h l := em.mp (hE.symm ▸ bound _ ((image_member_l e ei ef).mpr αm))
  let ψ := ct_sharp_family_m (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let σ' : Env M 5 := ⟨fun i => [ω,B,μ,m,D].get i,fun _ => ω⟩
  let τ' : Env N 5 := ⟨fun i => [u,B₀,s,l,D₀].get i,fun _ => u⟩
  have images : ∀ i, Ft_image_d Z order generic (σ'.bound i) (τ'.bound i) :=
    Fin.cases iu (Fin.cases iv (Fin.cases is (Fin.cases il (Fin.cases iD (fun i => Fin.elim0 i)))))
  have closed : ψ.FreeClosed := ct_sharp_family_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have fN : ∀ α, N.mem α l → N.mem u α → N.IsRegularCardinal L α → N.mem s α → Cr_sharp_club_d ZN u B₀ α D₀ :=
    (ct_sharp_family_sat_l ZN τ' ..).mp ((ft_project_elementary_l zC hw rank
      (Ct_carrier_d.refines_l I carrier) order generic ψ closed σ' τ' images).mpr
      ((ct_sharp_family_sat_l Z σ' ..).mpr (fun δ hδ hwδ reg hμδ => (family δ hδ hwδ reg hμδ).1)))
  have sharp := (fN h hl uh regH sh).image_l ZN ZE π pi pf
  rw [uE,real,hE] at sharp
  have wE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z generic) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  exact_pack ⟨e,ei,ef,ground,π,pi,pf,copies,D₀,B₁,iD,⟨wE,b₁⟩,sharp⟩

end YesMetaZFC.SetTheory.Stationary
