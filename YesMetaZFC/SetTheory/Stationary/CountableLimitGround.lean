import YesMetaZFC.SetTheory.Stationary.CountableLimitSeed
import YesMetaZFC.SetTheory.Stationary.FullGroundCover

/-! # 低塔种子在直极限秩段内的地面副本 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (hKP : M.Models KP)

private set_predicate cr_mc_native_d / cr_mc_m (X B F) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies cr_mc_native_sat_l :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_isBijectionFromTo_iff(F, X, B) ∧
    (∀ a b x y, rd_entry0_sat_l(a, x, F) → rd_entry0_sat_l(b, y, F) → (a ∈ b ↔ x ∈ y))⟫

end

private theorem cr_mc_sat_l (hKP : M.Models KP) {n} (σ : Env M n) (X B F : Term n) :
    Formula.satisfies σ (cr_mc_m X B F) ↔ M.TransitiveSet (B.eval σ) ∧
      Mc_iso_d (X.eval σ) (B.eval σ) (F.eval σ) := by
  simp only [cr_mc_m,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_isBijectionFromTo_iff (kp_pair_l hKP) hKP.1,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l hKP.1,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
  exact and_congr_right fun _ => ⟨fun ⟨bijection,member⟩ =>
    ⟨⟨fn0_of_function_l hKP bijection.1.1,
      fun y hy => (bijection.2 y hy).imp fun _ h => h.2,member⟩,bijection.1.2⟩,
    fun iso => ⟨iso.bijection_l hKP,iso.member⟩⟩

section Limit
variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))
local_alias "N₁" => ft_structure_l (ZFC.models_zf_l hZFC) h.order h.generic
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

theorem cr_image_member_l {x y : M.Domain} {p q : (N).Domain}
    (ip : Cr_image_d hZFC h x p) (iq : Cr_image_d hZFC h y q) :
    (N).mem p q ↔ M.mem x y :=
  (cr_to_high_member_l Z h.order h.generic ω η p q).symm.trans
    (ft_image_member_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ip iq)

/-- 这个副本及其坍塌图来自原始低塔极限，且在完整目标秩段内。 -/
theorem cr_ground_copy_l (s : Cr_stage_m Z ω η) {T : M.Domain}
    (hT : M.mem T s.set) (transT : M.TransitiveSet T)
    {t b : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d J t b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC) :
    ∃ (p B F : (N).Domain) (r : Ft_rep_m I₀ G), Ft_seed_d I₀ T r ∧
      ft_class_l Z h.order h.generic r = (k) p ∧
      (N).mem p b ∧ (N).mem B b ∧ (N).mem F b ∧
      (N₁).TransitiveSet ((k) B) ∧ Mc_iso_d (M := N₁) ((k) p) ((k) B) ((k) F) := by
  obtain_dep ⟨p,r,seed,eq⟩ := cr_seed_l hZFC h s hT
  obtain_dep ⟨v,jT⟩ := cr_image_total_l hZFC h T
  have hδm := (v_ordinal_l I₀ h.rank).transitive ρ h.below s.height (h.bound _ _ s.edge)
  have hsW := ZF.v_mem_l I₀ Z s.rank h.rank hδm
  have hv := (cr_image_member_l hZFC h jT ib).mpr (v_transitive_l I₀ h.rank _ hsW _ hT)
  have sub : (N).MemberSubset p v := by
    intro x hx
    have xp := (cr_to_high_member_l Z h.order h.generic ω η x p).mpr hx
    obtain_dep ⟨y,hy,jy⟩ := (ft_seed_exact_l hZFC h.omega h.rank h.carrier h.order h.generic seed _).mp (eq.symm ▸ xp)
    exact (cr_to_high_member_l Z h.order h.generic ω η x v).mp
      ((ft_image_member_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) jy jT).mpr hy)
  have hp := v_subset_mem_l J rank hv sub
  have trans := v_transitive_l J rank
  let A : (rt_model_l b nb).Domain := ⟨p,hp⟩
  have ext : Mc_ext_d A := by
    intro x hx y hy same
    apply Subtype.ext
    apply cr_to_high_injective_l Z h.order h.generic ω η
    have xp := (cr_to_high_member_l Z h.order h.generic ω η x.val p).mpr hx
    have yp := (cr_to_high_member_l Z h.order h.generic ω η y.val p).mpr hy
    apply ft_seed_extensional_l hZFC h.omega h.rank h.order h.generic (Ft_carrier_d.refines_l _ h.carrier) seed transT _ (eq.symm ▸ xp) _ (eq.symm ▸ yp)
    intro z hz
    have zh := eq ▸ hz
    obtain_dep ⟨u,hu,ju⟩ := (ft_seed_exact_l hZFC h.omega h.rank h.carrier h.order h.generic seed z).mp hz
    obtain_dep ⟨w,jw⟩ := cr_image_total_l hZFC h u
    have ew := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) jw ju).mpr rfl
    have wp := (cr_to_high_member_l Z h.order h.generic ω η w p).mp (ew.symm ▸ zh)
    have e := same ⟨w,trans p hp w wp⟩ wp
    exact ew ▸ ((cr_to_high_member_l Z h.order h.generic ω η w x.val).trans
      (e.trans (cr_to_high_member_l Z h.order h.generic ω η w y.val).symm))
  obtain_dep ⟨B,F,tB,mc,_⟩ := mc_collapse_l (ZF.models_kpi_l (ZFC.models_zf_l model)) ext
  have tB' : (N).TransitiveSet B.val := fun x hx y hy =>
    tB ⟨x,trans B.val B.property x hx⟩ hx ⟨y,trans x (trans B.val B.property x hx) y hy⟩ hy
  have mc' := gc_iso_up_l NZ.1 trans nb A B F mc
  let σ : Env (N) 3 := ⟨fun i => [p,B.val,F.val].get i,fun _ => p⟩
  let τ : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun _ => (k) p⟩
  let φ := cr_mc_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have truth := (cr_mc_sat_l (ZF.modelsKP NZ) σ (.bound 0) (.bound 1) (.bound 2)).mpr ⟨tB',mc'⟩
  have move := (cr_project_elementary_l hZFC h φ (by simp -implicitDefEqProofs [φ]) σ τ (fun _ => rfl)).mpr truth
  let hK := ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic))
  exact_pack ⟨p,B.val,F.val,r,seed,eq,hp,B.property,F.property,
    (cr_mc_sat_l hK τ (.bound 0) (.bound 1) (.bound 2)).mp move⟩

/-- 低塔种子覆盖的真实地面条件集，可在直极限秩段内逐项恢复其泛型迹。 -/
theorem cr_ground_generic_l (s : Cr_stage_m Z ω η) {T D : M.Domain}
    (hT : M.mem T s.set) (transT : M.TransitiveSet T)
    (hD : M.mem D T) (conditions : M.MemberSubset D P)
    {t b : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d J t b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC) :
    ∃ (p B F g : (N).Domain) (r : Ft_rep_m I₀ G),
      (N).mem p b ∧ (N).mem B b ∧ (N).mem F b ∧ (N).mem g b ∧ Ft_seed_d I₀ T r ∧
      ft_class_l Z h.order h.generic r = (k) p ∧
      (N₁).TransitiveSet ((k) B) ∧ Mc_iso_d (M := N₁) (ft_class_l Z h.order h.generic r) ((k) B) ((k) F) ∧
      ∀ p : (N₁).Domain, (N₁).mem p ((k) g) ↔
        ∃ a, M.mem a D ∧ G a ∧ Ft_copy_d hZFC h.order h.generic ((k) F) a p := by
  obtain_dep ⟨p,B,F,r,seed,eq,hp,hB,hF,trans,iso⟩ := cr_ground_copy_l hZFC h s hT transT ib rank nb model
  have mc : Mc_iso_d (M := N₁) (ft_class_l Z h.order h.generic r) ((k) B) ((k) F) := eq.symm ▸ iso
  obtain_dep ⟨d,hd,copy⟩ := (ft_seed_iso_copy_l hZFC h.omega h.rank h.order h.generic (Ft_carrier_d.refines_l _ h.carrier) seed trans mc).1 D hD
  have hK := ZFC.models_zf_l (ft_models_zfc_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic)
  obtain ⟨d₀,copyEq⟩ : ∃ d₀ : (N).Domain, (k) d₀ = d := by
    obtain_dep ⟨jD,ijD⟩ := cr_image_total_l hZFC h D
    have entry := copy.entry_l hZFC h.carrier h.order h.generic ijD
    let φ : Formula 1 3 := .existsE (rd_entry0_m (.bound 1) .newest (.bound 2))
    let σ : Env (N) 3 := ⟨fun i => [jD,F,B].get i,fun _ => jD⟩
    let τ : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun _ => (k) jD⟩
    have truth : Formula.satisfies τ φ :=
      (Formula.satisfies_exists_iff τ _).mpr ⟨d,(rd_entry0_sat_l hK.1 (τ.push d) (.bound 1) .newest (.bound 2)).mpr entry⟩
    obtain ⟨d₀,hd₀⟩ := (Formula.satisfies_exists_iff σ _).mp ((cr_project_elementary_l hZFC h φ
      (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) σ τ (fun _ => rfl)).mp truth)
    have moved := (cr_project_elementary_l hZFC h (rd_entry0_m (.bound 1) .newest (.bound 2))
      (by simp -implicitDefEqProofs) (σ.push d₀) (τ.push ((k) d₀)) (Fin.cases rfl (fun _ => rfl))).mpr hd₀
    have edge := (rd_entry0_sat_l hK.1 (τ.push ((k) d₀)) (.bound 1) .newest (.bound 2)).mp moved
    exact ⟨d₀,(fn0_function_l (ZF.modelsKP hK) mc.function).1.2 _ _ _ edge entry⟩
  subst d
  have hd₀ := (v_transitive_l J rank) B hB d₀ ((cr_to_high_member_l Z h.order h.generic ω η d₀ B).mp hd)
  let ψ : UnarySchema 1 := { code := closedₛ fg_selected_m (.bound 1) .newest }
  let σ : Env (N) 1 := ⟨fun _ => F,fun _ => F⟩
  obtain_dep ⟨g,sep⟩ := ZF.separation_exists_d NZ ψ σ d₀
  have hg := v_subset_mem_l J rank hd₀ (fun x hx => ((sep x).mp hx).1)
  let φ : Formula 1 3 := set[3] ⟪∀ x, x ∈ ⌜Term.bound 0⌝ₛ ↔
    x ∈ ⌜Term.bound 1⌝ₛ ∧ ⌜fg_selected_m⌝ₚ(⌜Term.bound 2⌝ₛ,x)⟫
  let ξ : Env (N) 3 := ⟨fun i => [g,d₀,F].get i,fun _ => F⟩
  let ν : Env (N₁) 3 := ⟨fun i => (k) (ξ.bound i),fun _ => (k) F⟩
  have truth : Formula.satisfies ξ φ := by
    simp only [φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff]
    exact sep
  have transported := (cr_project_elementary_l hZFC h φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    ξ ν (fun _ => rfl)).mpr truth
  have read : ∀ x, (N₁).mem x ((k) g) ↔ (N₁).mem x ((k) d₀) ∧ Fg_selected_d ((k) F) x := by
    simp only [φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_conj_iff,fg_selected_sat_l hK.1] at transported
    exact transported
  have pred := (ft_seed_iso_copy_l hZFC h.omega h.rank h.order h.generic (Ft_carrier_d.refines_l _ h.carrier) seed trans mc).2.2
  refine_pack ⟨p,B,F,g,r,hp,hB,hF,hg,seed,eq,trans,mc,fun x => (read x).trans ?_⟩
  constructor
  · rintro ⟨hx,hsel⟩
    obtain_dep ⟨a,ha,ap⟩ := (pred D _ copy x).mp hx
    exact ⟨a,ha,(fg_selected_generic_l hZFC h.omega h.rank h.carrier h.order h.generic transT
      (transT D hD a ha) (conditions a ha) seed trans mc ap).mp hsel,ap⟩
  · rintro ⟨a,ha,hG,ap⟩
    exact ⟨(pred D _ copy x).mpr ⟨a,ha,ap⟩,
      (fg_selected_generic_l hZFC h.omega h.rank h.carrier h.order h.generic transT
        (transT D hD a ha) (conditions a ha) seed trans mc ap).mpr hG⟩

end Limit
end YesMetaZFC.SetTheory.Stationary
