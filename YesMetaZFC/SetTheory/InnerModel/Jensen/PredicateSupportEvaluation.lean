import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportValue

/-! # 低序数名字的规范取值核验 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

noncomputable def pr_nv_eval_m {d} (v : Fin 12 → Term d) (x p P : Term d) : Formula 1 d :=
  .conj (pr_base_m (ra_ns_m (v 8) P (v 9) (v 10) (v 11)))
    (pr_skw_body_m (fun j => v ⟨j.val,by omega⟩) x p (v 9) (v 10) (v 11))

theorem pr_nv_eval_closed_l {d} (v : Fin 12 → Term d) (x p P : Term d)
    (hv : ∀ j, (v j).freeSupport = []) (hx : x.freeSupport = []) (hp : p.freeSupport = []) (hP : P.freeSupport = []) :
    (pr_nv_eval_m v x p P).FreeClosed :=
  ⟨pr_base_closed_l _ (ra_ns_m_freeClosed _ _ _ _ _ (hv _) hP (hv _) (hv _) (hv _)),
    pr_skw_body_closed_l _ _ _ _ _ _ (fun _ => hv _) hx hp (hv _) (hv _) (hv _)⟩

theorem pr_nv_eval_delta_l {d} (v : Fin 12 → Term d) (x p P : Term d) : Pr_delta_d (pr_nv_eval_m v x p P) :=
  .conj (.pure (ra_ns_delta_l ..)) (pr_skw_body_delta_l ..)

theorem pr_nv_eval_congr_l (k : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C A R) (tr : M.TransitiveSet C) {d e}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) e)
    {v : Fin 12 → Term d} {w : Fin 12 → Term e} {x p P : Term d} {y q Q : Term e}
    (h : ∀ j, (v j).eval ρ = (w j).eval η) (hx : x.eval ρ = y.eval η) (hp : p.eval ρ = q.eval η)
    (hP : P.eval ρ = Q.eval η) :
    Formula.satisfies ρ (pr_nv_eval_m v x p P) ↔ Formula.satisfies η (pr_nv_eval_m w y q Q) := by
  simp only [pr_nv_eval_m,Formula.satisfies_conj_iff,pr_base_sat_l _ k hs tr _ _ (ra_ns_delta_l ..),ra_ns_sat_l k,
    pr_eval_l,h,hP]
  exact and_congr_right fun _ => pr_skw_body_congr_l k hs tr _ _ (fun j => h ⟨j.val,by omega⟩) hx hp (h 9) (h 10) (h 11)

theorem pr_nv_eval_read_l (Z : M.Models ZF) {A α c C R L γ : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (x p P : Term d) :
    (∃ w, Formula.satisfies (rt_push_d ρ 12 w) (pr_nv_eval_m (fun j => .bound ⟨j.val,by omega⟩)
      (rt_lift_m 8 (rt_lift_m 4 x)) (rt_lift_m 8 (rt_lift_m 4 p)) (rt_lift_m 8 (rt_lift_m 4 P)))) ↔
      Ra_nv_val_d (ZF.modelsKP Z) A C L (p.eval ρ).val (P.eval ρ).val (x.eval ρ).val := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  rw [← rt_exists_sat_l]
  change Formula.satisfies ρ (rt_exists_m 4 (rt_exists_m 8 (pr_nv_eval_m _ _ _ _))) ↔ _
  simp only [rt_exists_sat_l]
  have sat (a : Fin 4 → {y // M.mem y C}) (v : Fin 8 → {y // M.mem y C}) :
      Formula.satisfies (rt_push_d (rt_push_d ρ 4 a) 8 v) (pr_nv_eval_m (fun j => .bound ⟨j.val,by omega⟩)
        (rt_lift_m 8 (rt_lift_m 4 x)) (rt_lift_m 8 (rt_lift_m 4 p)) (rt_lift_m 8 (rt_lift_m 4 P))) ↔
      Ra_ns_d k (a 0).val (P.eval ρ).val (a 1).val (a 2).val (a 3).val ∧
      Formula.satisfies (rt_push_d (rt_push_d ρ 4 a) 8 v) (pr_skw_body_m (fun j => .bound ⟨j.val,by omega⟩)
        (rt_lift_m 8 (rt_lift_m 4 x)) (rt_lift_m 8 (rt_lift_m 4 p)) (.bound 9) (.bound 10) (.bound 11)) := by
    rw [pr_nv_eval_m,Formula.satisfies_conj_iff,pr_base_sat_l I k hs tr _ _ (ra_ns_delta_l ..),ra_ns_sat_l k]
    simp only [pr_eval_l]
    rw [(rt_lift_eval_l (rt_push_d ρ 4 a) v (rt_lift_m 4 P)).trans (rt_lift_eval_l ρ a P)]
    rfl
  have val (a : Fin 4 → {y // M.mem y C}) := by
    have read := pr_skw_body_read_l Z oa hC og hL hs (fun _ _ => Iff.rfl)
      (rt_push_d ρ 4 a) (rt_lift_m 4 x) (rt_lift_m 4 p) (.bound 1) (.bound 2) (.bound 3)
    rw [rt_lift_eval_l ρ a p,rt_lift_eval_l ρ a x] at read
    exact read
  constructor
  · rintro ⟨a,v,h⟩
    obtain ⟨name,cert⟩ := (sat a v).mp h
    exact ⟨(a 0).val,(a 0).property,(a 1).val,(a 2).val,(a 3).val,name,(val a).mp ⟨v,cert⟩⟩
  · rintro ⟨W,wC,a,i,s,name,value⟩
    let v : Fin 4 → {y // M.mem y C} := fun j =>
      [⟨W,wC⟩,⟨a,tr W wC a name.1⟩,⟨i,tr W wC i name.2.1⟩,⟨s,tr W wC s name.2.2.1⟩].get j
    obtain_dep ⟨w,cert⟩ := (val v).mpr value
    exact ⟨v,w,(sat v w).mpr ⟨name,cert⟩⟩

/-- 单个名字的三个参数依次是取值、序数支持和标准参数。 -/
noncomputable def pr_nv_point_m : Formula 1 3 :=
  rt_exists_m 12 (pr_nv_eval_m (fun i => .bound ⟨i.val,by omega⟩) (.bound 12) (.bound 14) (.bound 13))

theorem pr_nv_point_sigma1_l : Pr_sigma1_d pr_nv_point_m :=
  (Pr_sigma1_d.bounded (pr_nv_eval_delta_l ..)).rt_exists_l

theorem pr_nv_point_closed_l : pr_nv_point_m.FreeClosed :=
  (rt_exists_closed_l _).mpr (pr_nv_eval_closed_l _ _ _ _ (fun _ => rfl) rfl rfl rfl)

theorem pr_nv_point_read_l (Z : M.Models ZF) {A α c C R L γ : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 3) :
    Formula.satisfies ρ pr_nv_point_m ↔
      Ra_nv_val_d (ZF.modelsKP Z) A C L (ρ.bound 2).val (ρ.bound 1).val (ρ.bound 0).val :=
  (rt_exists_sat_l ..).trans (pr_nv_eval_read_l Z oa hC og hL hs ρ (.bound 0) (.bound 2) (.bound 1))

end YesMetaZFC.SetTheory.InnerModel
