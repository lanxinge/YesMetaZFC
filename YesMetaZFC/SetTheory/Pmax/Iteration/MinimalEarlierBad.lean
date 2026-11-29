import YesMetaZFC.SetTheory.Pmax.Iteration.WindowSeedCover
import YesMetaZFC.SetTheory.Pmax.Iteration.BadOriginalMinimum
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCutBadWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLiftedFilters
import YesMetaZFC.Model.SetTheory.Reflection.SourceTransfer
import YesMetaZFC.Model.SetTheory.Internal.MemberCut

/-! # 大史较早失败与原根最小性矛盾 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {F : Structure.{v}} (CM : M.Models ZFC) (CF : F.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W" => ZFC.models_zf_l CF
local notation "K'" => ZF.modelsKP W
local notation "I'" => kp_pair_l K'

/-- 辅助外层中的大史若提前失败，窗口参数仍来自同一旧根。
    在旧大壳选出遗传截面，再于实际外层构造较短坏史并反驳旧根的最小性。 -/
theorem il_min_earlier_bad_false_l
    {ω N c R z m D : M.Domain} {H i b B S : F.Domain} {v : Fin 8 → F.Domain}
    (wf : WellFounded M.mem) (wfF : WellFounded F.mem) (enumerate : Nat → F.Domain) (onto : Function.Surjective enumerate)
    (e : M.Domain → F.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, F.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (covers : Il_window_covers_d kp) (theory : Il_section_theory_d Z ω src kp)
    (thN : Sc_theory_d I ω N R) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (γ χ₀ η₀ κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J) (uN : Sc_uniform_d I ω N R κ.val)
    (minimum : Il_min_original_d kp γ χ₀ η₀ J)
    (lift : Il_lifted_d W (e ω) (e z) (e κ.val) (e J.val) H (e c) (e m) (e D) v) (hH : F.IsSetFunction I' H)
    (linear : ∀ k j, F.mem j (v 0) → F.mem k j → Rd_entry_d k j (v 1)) (hz : ∀ x, ¬ F.mem x (e z))
    (short : F.mem i (e γ.val)) (ib : Rd_entry_d i b (v 4)) (dst : Smdl_d I' b B S)
    (bad : ¬ WellFounded (smdl_structure_l I' (R := S) dst.2.1).mem) : False := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j (x : L.Domain) : M.Domain := x.val
  have jfull := smem_full_l I src trN
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf j wf)
  let f := e ∘ j
  have full x y : F.mem y (f x) ↔ ∃ a, L.mem a x ∧ f a = y := by
    refine (ef (j x) y).trans ⟨?_,?_⟩
    · rintro ⟨a,ha,eq⟩
      obtain ⟨u,ux,rfl⟩ := (jfull x a).mp ha
      exact ⟨u,ux,eq⟩
    · rintro ⟨a,ax,eq⟩
      exact ⟨j a,(jfull x (j a)).mpr ⟨a,ax,rfl⟩,eq⟩
  have fi := ei.comp ji
  obtain ⟨δ,shortL,δi⟩ := (full γ i).mp short
  obtain ⟨t,tseed,_⟩ := minimum.1
  have oδ := tseed.1.mem shortL
  have srcF := image_smem_l e ei ef K K' src
  let L' := smdl_structure_l I' (R := e R) srcF.1.2.1
  have kpF := image_smdl_models_l e ei ef K K' src.1 kp
  have trF := image_transitive_l e ef trN
  have hwF := il_aux_omega_image_l K wf W.1 e ei ef hw
  obtain ⟨g,_,gonto,ge,grel⟩ := image_smdl_iso_l e ei ef K K' src.1
  let σ : Env L 0 := ⟨Fin.elim0,fun _ => γ⟩
  have rankF : Il_local_rank_d (M := L') := (il_local_rank_sat_l kpF (image_env_l g σ)).mp
    ((formula_image_l g gonto grel _ σ).mp ((il_local_rank_sat_l kp σ).mpr rank))
  have diag := lift.1
  have zc := lift.2.2.1.1
  have hi := (diag.model_domain i).mpr ⟨b,ib⟩
  obtain ⟨p,zp⟩ := il_root_map_l W diag linear hz ((diag.model_domain (e z)).mpr ⟨e c,zc⟩) hi
  have mem {x y} : F.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  obtain ⟨_,steps⟩ := il_lifted_filters_l CF lift hH
  obtain ⟨η',a,ηa,oη',window⟩ := il_diagram_bad_window_l W hwF hz diag zc steps lift.2.2.2.2 linear
    (mem.mpr κ.property) (mem.mpr J.property) srcF.1 kpF rankF zp ib dst bad
  obtain ⟨η,rfl⟩ := gonto η'
  let ρ : Env L 1 := ⟨fun _ => η,fun _ => η⟩
  have oη : L.IsOrdinal η := (Formula.satisfies_isOrdinal_iff ρ .newest).mp
    ((formula_image_l g gonto grel (Formula.isOrdinal .newest) ρ).mpr
      ((Formula.satisfies_isOrdinal_iff (image_env_l g ρ) .newest).mpr oη'))
  obtain ⟨χ,P,s,seed,wEq,kEq,budget,root,kpE,th,un⟩ := il_window_cover_seed_l CM wf hw src trN kp weak covers theory
    wω δ κ η J oδ oκ oη ideal.1 points
  obtain ⟨w,_,_,_,_,_,_,trE,kE,_,_⟩ := il_window_seed_image_l kp Z weak.power wfL j ji jfull seed
  obtain ⟨w',_,_,_,endα,empty,rootF,_,kEF,jEF,ηEF⟩ := il_window_seed_image_l kp W weak.power wfL f fi full seed
  have wEq' : f (s 0) = e ω := congrArg e wEq
  have zEq : f (s 4) = e z := W.1.eq_of_same_members _ _ fun x => iff_of_false (empty x) (hz x)
  have kEF' := image_smdl_models_l e ei ef K K' root.1 kpE
  have thEF := image_sc_theory_l e ei ef Z W w w' root.1 th
  have unEF := image_sc_uniform_l e ei ef Z W w w' root trE kE un
  have thNF := image_sc_theory_l e ei ef Z W hw hwF src.1 thN
  have uNF := image_sc_uniform_l e ei ef Z W hw hwF src trN κ.property uN
  have pE : M.mem P.val (s 7).val := (smem_member_l I src.1 src.2 P (s 7)).mp budget.2.2.1
  have mF : F.mem (f (s 7)) (e N) := mem.mpr (s 7).property
  obtain ⟨sub,cut⟩ := smem_cut_l K' srcF trF mF rootF
  let ξ : Env L 3 := ⟨Fin.cases κ (Fin.cases (s 7) (fun _ => P)),fun _ => κ⟩
  have bd := (il_budget_sat_l kpF.1 (image_env_l g ξ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((formula_image_l g gonto grel _ ξ).mp ((il_budget_sat_l kp.1 ξ (.bound 0) (.bound 1) (.bound 2)).mpr budget))
  let ψ : Env L 2 := ⟨Fin.cases κ (fun _ => J),fun _ => κ⟩
  have id := (id_ideal_sat_l (image_env_l g ψ) (.bound 0) (.bound 1)).mp
    ((formula_image_l g gonto grel _ ψ).mp ((id_ideal_sat_l ψ (.bound 0) (.bound 1)).mpr ideal))
  have raw : ¬ WellFounded (fun x y : {x // F.mem x B ∧ Rd_entry_d x a S} => Rd_entry_d x.val y.val S) := by
    intro well
    let t (x : {x : (smdl_structure_l I' (R := S) dst.2.1).Domain // Rd_entry_d x.val a S}) :
        {x // F.mem x B ∧ Rd_entry_d x a S} := ⟨x.val.val,x.val.property,x.property⟩
    exact window (InvImage.wf t well)
  have kk : f (s 5) = e κ.val := congrArg f kEq
  have bd₀ : Il_budget_d (M := L') ⟨e κ.val,mem.mpr κ.property⟩ ⟨f (s 7),mF⟩ ⟨e P.val,mem.mpr P.property⟩ := by
    have hκ : g κ = ⟨e κ.val,mem.mpr κ.property⟩ := Subtype.ext (ge κ)
    have hD : g (s 7) = ⟨f (s 7),mF⟩ := Subtype.ext (ge (s 7))
    have hP : g P = ⟨e P.val,mem.mpr P.property⟩ := Subtype.ext (ge P)
    change Il_budget_d (g κ) (g (s 7)) (g P) at bd
    simpa only [hκ,hD,hP] using bd
  have id₀ : Id_ideal_d (M := L') ⟨e κ.val,mem.mpr κ.property⟩ ⟨e J.val,mem.mpr J.property⟩ := by
    have hκ : g κ = ⟨e κ.val,mem.mpr κ.property⟩ := Subtype.ext (ge κ)
    have hJ : g J = ⟨e J.val,mem.mpr J.property⟩ := Subtype.ext (ge J)
    change Id_ideal_d (g κ) (g J) at id
    simpa only [hκ,hJ] using id
  have movedη : Rd_entry_d (e η.val) a p := ge η ▸ ηa
  have cert := il_diagram_cut_bad_window_l CF (η := e η.val) wfF hwF (ZFC.dc_l I' CF hwF)
    diag zc steps lift.2.2.2.2 linear hz sub cut
    mF (kk ▸ kEF) (mem.mpr pE) jEF ηEF kEF' kpF bd₀ id₀ (wEq' ▸ thEF) thNF (kk ▸ wEq' ▸ unEF) uNF
    (δi ▸ endα) ib dst zp movedη raw
  have cert' : Il_bad_window_d W (f (s 0)) (f (s 3)) (f (s 4)) (f (s 5)) (f J) (f δ) (f η) (f (s 9)) := by
    change Il_bad_window_d W (f (s 0)) (f (s 3)) (f (s 4)) (f (s 5)) (e J.val) (f δ) (e η.val) (f (s 9))
    simpa only [wEq',zEq,kk,δi] using cert
  let a₀ : Fin 4 → L.Domain := Fin.cases δ (Fin.cases χ (Fin.cases η (fun _ => J)))
  let a₁ : Fin 4 → L.Domain := Fin.cases γ (Fin.cases χ₀ (Fin.cases η₀ (fun _ => J)))
  have min' := il_min_original_iso_l kp kpF g gonto grel a₁ minimum
  have seedG := il_window_seed_iso_l kp kpF g gonto grel a₀ s seed
  have data := seedG
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rootG,_⟩ := data
  have weakF : Mh_weak_ground_d kpF := weak.transfer_l σ (image_env_l g σ)
    (fun φ _ => (formula_image_l g gonto grel φ σ).mp)
  let jF (x : L'.Domain) : F.Domain := x.val
  have jFF := smem_full_l I' srcF trF
  have jFi : Function.Injective jF := fun _ _ h => Subtype.ext h
  have wfL' : WellFounded L'.mem := Subrelation.wf
    (fun h => (smem_member_l I' srcF.1 srcF.2 _ _).mp h) (InvImage.wf jF wfF)
  have kG : ∀ h : ∃ x, F.mem x (g (s 7)).val,
      (smdl_structure_l I' (R := (g (s 8)).val) h).Models KP := by
    rw [ge (s 7),ge (s 8)]
    exact fun _ => kEF'
  have thG : Sc_theory_d I' (g (s 0)).val (g (s 7)).val (g (s 8)).val := by
    rw [ge (s 0),ge (s 7),ge (s 8)]
    exact thEF
  have unG : Sc_uniform_d I' (g (s 0)).val (g (s 7)).val (g (s 8)).val (g (s 5)).val := by
    rw [ge (s 0),ge (s 7),ge (s 8),ge (s 5)]
    exact unEF
  have badG : Il_bad_window_d W (g (s 0)).val (g (s 3)).val (g (s 4)).val (g (s 5)).val
      (g J).val (g δ).val (g η).val (g (s 9)).val := by
    rw [ge (s 0),ge (s 3),ge (s 4),ge (s 5),ge J,ge δ,ge η,ge (s 9)]
    exact cert'
  have smaller := il_aux_original_recover_l kpF CF weakF.sep weakF.power weakF.enum rankF wfL' wfF jF jFi jFF
    enumerate onto seedG rootG (kG _) thG unG badG
  exact min'.2.1 (g δ) ((grel δ γ).mp shortL) (g χ) (g η) smaller

end YesMetaZFC.SetTheory.Pmax
