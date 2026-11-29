import YesMetaZFC.SetTheory.Pmax.Iteration.MinimalEarlierBad
import YesMetaZFC.SetTheory.Pmax.Iteration.MinimalLiftedTail
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursion

/-! # 在首份坏史的同一辅助外层闭合最小性反证 -/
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

/-- 最小候选在成员满外层实现后，于该外层完成整条提升和反证。
    早于候选长度的失败回送原根，末端失败在较早大行坍塌后缩尾。 -/
theorem il_min_realized_false_l {ω N c R : M.Domain}
    (wf : WellFounded M.mem) (wfF : WellFounded F.mem) (enumerate : Nat → F.Domain) (onto : Function.Surjective enumerate)
    (e : M.Domain → F.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, F.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (covers : Il_window_covers_d kp) (theory : Il_section_theory_d Z ω src kp)
    (thN : Sc_theory_d I ω N R) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (a : Fin 4 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (ideal : Id_ideal_d κ (a 3)) (points : Id_nonprincipal_d κ (a 3))
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ (a 3))
    (uN : Sc_uniform_d I ω N R κ.val)
    (s : Fin 10 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (minimum : Il_min_original_d kp (a 0) (a 1) (a 2) (a 3))
    (seed : Il_window_seed_d kp (a 0) (a 1) (a 2) (a 3) s)
    (bad : Il_bad_window_d W (e (s 0).val) (e (s 3).val) (e (s 4).val) (e (s 5).val)
      (e (a 3).val) (e (a 0).val) (e (a 2).val) (e (s 9).val)) : False := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j (x : L.Domain) : M.Domain := x.val
  have jf := smem_full_l I src trN
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf j wf)
  obtain ⟨w,_,_,_,_,_,root,trD,kD,jD,_⟩ := il_window_seed_image_l kp Z weak.power wfL j ji jf seed
  have cert := seed
  obtain ⟨_,_,_,_,_,_,_,_,oκ,union,_,_,_,_,_,_,_,_,rootL,P,bd⟩ := cert
  have eqκ : s 5 = κ := kp.1.eq_of_same_members _ _ (fun x => (union x).trans ((il_ideal_union_l ideal.1 points) x).symm)
  have eqω : (s 0).val = ω := Z.1.eq_of_same_members _ _ fun x => ⟨w.2 ω hw.1 x,hw.2 _ w.1 x⟩
  have wEq : s 0 = ⟨ω,wN⟩ := Subtype.ext eqω
  obtain ⟨_,kpD,thD,uD⟩ := il_window_candidate_root_l CM wf hw src trN kp theory seed rootL
  have hwF := il_aux_omega_image_l K wf W.1 e ei ef hw
  have wF : F.IsOmega (e (s 0).val) := congrArg e eqω ▸ hwF
  have srcF := image_smem_l e ei ef K K' src
  have rootF := image_smem_l e ei ef K K' root
  have trF := image_transitive_l e ef trN
  let L' := smdl_structure_l I' (R := e R) srcF.1.2.1
  have mem {x y} : F.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  let f (x : L.Domain) : L'.Domain := ⟨e x.val,mem.mpr x.property⟩
  have fs : Function.Surjective f := fun x => by
    obtain ⟨y,hy,eq⟩ := (ef N x.val).mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext eq⟩
  have fr (x y : L.Domain) : L.mem x y ↔ L'.mem (f x) (f y) := image_entry_iff_l e ei ef (KP.exists_pair K) W.1 x.val y.val R
  have kL := image_smdl_models_l e ei ef K K' src.1 kp
  have kD' := image_smdl_models_l e ei ef K K' root.1 kpD
  have thD' := image_sc_theory_l e ei ef Z W w wF root.1 thD
  have uD' := image_sc_uniform_l e ei ef Z W w wF root trD kD uD
  have thN' := image_sc_theory_l e ei ef Z W hw hwF src.1 thN
  have uN' := image_sc_uniform_l e ei ef Z W hw hwF src trN κ.property uN
  let ξ : Env L 0 := ⟨Fin.elim0,fun _ => a 0⟩
  have rank' := (il_local_rank_sat_l kL (image_env_l f ξ)).mp
    ((formula_image_l f fs fr _ ξ).mp ((il_local_rank_sat_l kp ξ).mpr rank))
  have weak' : Mh_weak_ground_d kL := weak.transfer_l ξ (image_env_l f ξ)
    (fun φ _ => (formula_image_l f fs fr φ ξ).mp)
  let η : Env L 1 := ⟨fun _ => ⟨ω,wN⟩,fun _ => a 0⟩
  have wω' := (Formula.satisfies_isOmega_iff (image_env_l f η) .newest).mp
    ((formula_image_l f fs fr _ η).mp ((Formula.satisfies_isOmega_iff η .newest).mpr wω))
  let β : Env L 3 := ⟨Fin.cases (s 5) (Fin.cases (s 7) (fun _ => P)),fun _ => P⟩
  have bd' : Il_budget_d (f (s 5)) (f (s 7)) (f P) :=
    (il_budget_sat_l kL.1 (image_env_l f β) (.bound 0) (.bound 1) (.bound 2)).mp
      ((formula_image_l f fs fr _ β).mp ((il_budget_sat_l kp.1 β (.bound 0) (.bound 1) (.bound 2)).mpr bd))
  let σ : Env L 2 := ⟨Fin.cases κ (fun _ => a 3),fun _ => κ⟩
  have id' : Id_ideal_d (f κ) (f (a 3)) := (id_ideal_sat_l (image_env_l f σ) (.bound 0) (.bound 1)).mp
    ((formula_image_l f fs fr _ σ).mp ((id_ideal_sat_l σ (.bound 0) (.bound 1)).mpr ideal))
  let τ : Env L 3 := ⟨Fin.cases ⟨ω,wN⟩ (Fin.cases κ (fun _ => a 3)),fun _ => a 0⟩
  have prec' : Id_precipitous_d (f ⟨ω,wN⟩) (f κ) (f (a 3)) :=
    (id_precipitous_sat_l kL.1 (image_env_l f τ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((formula_image_l f fs fr _ τ).mp ((id_precipitous_sat_l kp.1 τ (.bound 0) (.bound 1) (.bound 2)).mpr prec))
  obtain ⟨T,Q,G,H,b,Y,S,l,y,g,small,linear,zα,hz,start,steps,limits,endα,leg,last,dst,ey,down⟩ := bad
  let w := e (s 0).val
  have mF : F.mem (e (s 7).val) (e N) := (f (s 7)).property
  obtain ⟨sub,cut⟩ := smem_cut_l K' srcF trF mF rootF
  have id₀ : Id_ideal_d (f (s 5)) (f (a 3)) := eqκ.symm ▸ id'
  have thN₀ : Sc_theory_d I' w (e N) (e R) := by simpa only [w,eqω] using thN'
  have uN₀ : Sc_uniform_d I' w (e N) (e R) (e (s 5).val) := by
    simpa only [w,eqω,eqκ] using uN'
  obtain ⟨_,Q',G',B,F₀,_,lift⟩ := il_history_lift_l CF wF small linear hz start steps limits sub mF cut
    (mem.mpr kD) (mem.mpr jD) (f P).property kD' kL thD' thN₀ uD' uN₀ bd' id₀
  let v : Fin 8 → F.Domain := fun i => [e (s 3).val,T,Q,G,Q',G',B,F₀].get i
  have lg : It_diagram_d I' w (e (s 3).val) T Q' G' := lift.1
  have pair : Il_pair_rows_d I' (e (s 3).val) Q G Q' G' B F₀ := lift.2.1
  let γ := e (a 0).val
  obtain ⟨b',Y',S',last',dst'⟩ := lg.model_l W endα.predecessor_mem
  obtain ⟨m,mv⟩ := (pair.marker_domain γ).mp endα.predecessor_mem
  obtain ⟨p,pv⟩ := (pair.factor_domain γ).mp endα.predecessor_mem
  obtain ⟨_,fn,_,rel⟩ := pair.row γ m p b Y S b' Y' S' mv pv last last' dst dst'
  have bad' : ¬ WellFounded (smdl_structure_l I' (R := S') dst'.2.1).mem := by
    intro good
    let X := smdl_structure_l I' (R := S) dst.2.1
    let X' := smdl_structure_l I' (R := S') dst'.2.1
    have values (x : X.Domain) : ∃ y : X'.Domain, Rd_entry_d x.val y.val p := by
      obtain ⟨y,hy,xy⟩ := fn.1.2.2 x.val x.property
      exact ⟨⟨y,hy⟩,xy⟩
    obtain ⟨v,vp⟩ := Classical.axiomOfChoice values
    exact il_descent0_not_wf_l W wF dst down
      (Subrelation.wf (fun {x y} xy => (rel x.val y.val _ _ (vp x) (vp y)).mp xy) (InvImage.wf v good))
  have goodRoot : WellFounded L'.mem := Subrelation.wf
    (fun h => (smem_member_l I' srcF.1 srcF.2 _ _).mp h) (InvImage.wf Subtype.val wfF)
  have wω₀ : L'.IsOmega (f (s 0)) := wEq.symm ▸ wω'
  have prec₀ : Id_precipitous_d (f (s 0)) (f (s 5)) (f (a 3)) := wEq.symm ▸ eqκ.symm ▸ prec'
  obtain ⟨i,b₀,X,V,mi,le,ib,li,bi,earlier⟩ := il_lifted_select_bad_limit_l W wfF wF lift srcF.1 kL
    weak' thN₀ rank' wω₀ id₀ prec₀ hz goodRoot last' dst' bad'
  rcases le with eq | lt
  · subst i
    let a' (i : Fin 4) := f (a i)
    let s' (i : Fin 10) := f (s i)
    have min' := il_min_original_iso_l kp kL f fs fr a minimum
    have seed' := il_window_seed_iso_l kp kL f fs fr a s seed
    exact il_min_lifted_tail_false_l CF wfF enumerate onto wF srcF trF kL weak' rank' a' s' min' seed'
      rootF kD' thD' uD' small linear lift steps limits li start last dst leg ey down earlier
  · have lift₀ : Il_lifted_d W (e ω) (e (s 4).val) (e κ.val) (e (a 3).val) H (e c) (e (s 7).val) (e (s 7).val) v := by
      rw [← eqω,← eqκ]
      exact lift
    exact il_min_earlier_bad_false_l CM CF wf wfF enumerate onto e ei ef hw src trN kp weak rank covers theory
      thN wω (a 0) (a 1) (a 2) κ (a 3) (eqκ ▸ oκ) ideal points uN minimum lift₀ steps.1 linear hz lt ib mi bi

end YesMetaZFC.SetTheory.Pmax
