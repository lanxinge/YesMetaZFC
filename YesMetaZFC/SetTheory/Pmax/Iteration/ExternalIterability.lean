import YesMetaZFC.SetTheory.Pmax.Iteration.MinimalOriginal
import YesMetaZFC.SetTheory.Pmax.Iteration.WindowSeedCover

/-! # 给定原理想迭代史的外部良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在可枚举的良基母背景中，满足局部闭性的大根的原理想历史在根内各阶段真实良基。 -/
theorem il_external_history_wf_l {ω N c R α T Q G H z i b B S : M.Domain}
    (wf : WellFounded M.mem) (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (covers : Il_window_covers_d kp) (theory : Il_section_theory_d Z ω src kp)
    (thN : Sc_theory_d I ω N R) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ J)
    (uN : Sc_uniform_d I ω N R κ.val) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zc : Rd_entry_d z c Q) (steps : Il_input_successors_d Z ω α Q G z κ.val J.val H)
    (limits : Il_input_limits_d Z α Q G) (iN : M.mem i N) (ib : Rd_entry_d i b Q) (dst : Smdl_d I b B S) :
    WellFounded (smdl_structure_l I (R := S) dst.2.1).mem := by
  apply Classical.byContradiction
  intro bad
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j (x : L.Domain) : M.Domain := x.val
  have jf := smem_full_l I src trN
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf j wf)
  let δ : L.Domain := ⟨i,iN⟩
  let ρ : Env L 1 := ⟨fun _ => δ,fun _ => δ⟩
  have hi := (diag.model_domain i).mpr ⟨b,ib⟩
  have oδ : L.IsOrdinal δ := (KP.ord0_sat_l kp ρ .newest).mp
    ((smem_delta_image_l I src trN (KP.ord0_delta_l .newest) ρ).mpr
      ((KP.ord0_sat_l K (image_env_l j ρ) .newest).mpr (diag.order.ordinal.mem hi)))
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear hz ((diag.model_domain z).mpr ⟨c,zc⟩) hi
  obtain_dep ⟨η,a,ηa,oη,window⟩ := il_diagram_bad_window_l Z hw hz diag zc steps limits linear
    κ.property J.property src.1 kp rank zp ib dst bad
  obtain_dep ⟨χ,P,s,seed,wEq,kEq,bd,root,kH,th,uH⟩ := il_window_cover_seed_l CM wf hw src trN kp weak covers theory
    wω δ κ η J oδ oκ oη ideal.1 points
  obtain_dep ⟨_,_,_,_,endα,empty,_,_,kD,jD,eD⟩ := il_window_seed_image_l kp Z weak.power wfL j ji jf seed
  have kz : (s 4).val = z := Z.1.eq_of_same_members _ _ fun x => iff_of_false (empty x) (hz x)
  have kv : (s 5).val = κ.val := congrArg Subtype.val kEq
  have data := seed
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,_⟩ := data
  obtain_dep ⟨sub,cut⟩ := smem_cut_l K src trN (s 7).property root
  have pD : M.mem P.val (s 7).val := (smem_member_l I src.1 src.2 P (s 7)).mp bd.2.2.1
  have raw : ¬ WellFounded (fun x y : {x // M.mem x B ∧ Rd_entry_d x a S} => Rd_entry_d x.val y.val S) := by
    intro good
    let f (x : {x : (smdl_structure_l I (R := S) dst.2.1).Domain // Rd_entry_d x.val a S}) :
        {x // M.mem x B ∧ Rd_entry_d x a S} := ⟨x.val.val,x.val.property,x.property⟩
    exact window (InvImage.wf f good)
  have h := il_diagram_cut_bad_window_l CM wf hw (ZFC.dc_l I CM hw) diag zc steps limits linear hz sub cut
    (s 7).property (kv ▸ kD) pD jD eD kH kp bd ideal (wEq ▸ th) thN (kv ▸ wEq ▸ uH) uN endα ib dst zp ηa raw
  have cert : Il_bad_window_d Z (j (s 0)) (j (s 3)) (j (s 4)) (j (s 5)) (j J) (j δ) (j η) (j (s 9)) := by
    change Il_bad_window_d Z (s 0).val (s 3).val (s 4).val (s 5).val J.val i η.val (s 9).val
    simpa only [wEq,kz,kv] using h
  have original := il_aux_original_recover_l kp CM weak.sep weak.power weak.enum rank wfL wf j ji jf
    enumerate onto seed r kH th uH cert
  exact il_no_original_bad_l CM wf enumerate onto hw src trN kp weak rank covers theory thN wω
    κ J δ χ η ideal points prec uN original

end YesMetaZFC.SetTheory.Pmax
