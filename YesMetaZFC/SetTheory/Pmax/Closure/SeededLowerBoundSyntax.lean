import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive

/-! # 带种子严格下界的有限有界证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private noncomputable def cl_saved_slot_m {d} (i : Fin 19) : Term (d+19) :=
  .bound (i.castAdd d |>.cast (Nat.add_comm _ _))

private theorem cl_saved_slot_eval_l {d} (ρ : Env M d) (v : Fin 19 → M.Domain) (i : Fin 19) :
    (cl_saved_slot_m i).eval (rt_push_d ρ 19 v) = v i := rt_push_new_l ρ v i

private noncomputable def cl_saved_with_m {d} (D ω z κ a J p : Term d) (test : Formula 1 (d+19)) : Formula 1 d :=
  rt_bexists_m 19 D (.conj
    (cl_record0_m (rt_lift_m 19 ω) (rt_lift_m 19 z) (rt_lift_m 19 κ) (rt_lift_m 19 a)
      (rt_lift_m 19 p) cl_saved_slot_m)
    (.conj (Formula.extensionalEq (cl_saved_slot_m 18) (rt_lift_m 19 J)) test))

private theorem cl_saved_with_delta_l {d} (D ω z κ a J p : Term d) {test : Formula 1 (d+19)}
    (h : test.IsDelta0) : (cl_saved_with_m D ω z κ a J p test).IsDelta0 :=
  rt_bexists_delta_l D (.conj (cl_record0_delta_l ..) (.conj (.atom ..) h))

private theorem cl_lift_closed_l {d} (n : Nat) {t : Term d} (h : t.freeSupport = []) :
    (rt_lift_m n t).freeSupport = [] := by simpa [rt_lift_m] using h

private theorem cl_saved_with_closed_l {d} (D ω z κ a J p : Term d) (test : Formula 1 (d+19))
    (hD : D.freeSupport = []) (hω : ω.freeSupport = []) (hz : z.freeSupport = [])
    (hκ : κ.freeSupport = []) (ha : a.freeSupport = []) (hJ : J.freeSupport = []) (hp : p.freeSupport = [])
    (h : test.FreeClosed) : (cl_saved_with_m D ω z κ a J p test).FreeClosed := by
  apply rt_bexists_closed_l _ _ hD
  exact ⟨cl_record0_m_freeClosed _ _ _ _ _ _ (cl_lift_closed_l 19 hω) (cl_lift_closed_l 19 hz)
    (cl_lift_closed_l 19 hκ) (cl_lift_closed_l 19 ha) (cl_lift_closed_l 19 hp) (fun _ => rfl),
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,cl_lift_closed_l 19 hJ⟩,h⟩

private theorem cl_saved_with_sat_l (K : M.Models KP) {d} (ρ : Env M d)
    (D ω z κ a J p : Term d) (test : Formula 1 (d+19)) :
    Formula.satisfies ρ (cl_saved_with_m D ω z κ a J p test) ↔
      ∃ v : Fin 19 → M.Domain, (∀ i, M.mem (v i) (D.eval ρ)) ∧
        Cl_limit_record_d (ω.eval ρ) (z.eval ρ) (κ.eval ρ) (a.eval ρ) (p.eval ρ) v ∧
        v 18 = J.eval ρ ∧ Formula.satisfies (rt_push_d ρ 19 v) test := by
  refine (rt_bexists_sat_l ρ D _).trans (exists_congr fun v => and_congr_right fun _ => ?_)
  let η := rt_push_d ρ 19 v
  have values : (fun i => (cl_saved_slot_m i).eval η) = v := funext (cl_saved_slot_eval_l ρ v)
  have saved := cl_record0_sat_l K η (rt_lift_m 19 ω) (rt_lift_m 19 z) (rt_lift_m 19 κ)
    (rt_lift_m 19 a) (rt_lift_m 19 p) cl_saved_slot_m
  have check : Formula.satisfies η (cl_record0_m (rt_lift_m 19 ω) (rt_lift_m 19 z) (rt_lift_m 19 κ)
      (rt_lift_m 19 a) (rt_lift_m 19 p) cl_saved_slot_m) ↔
      Cl_record0_d (ω.eval ρ) (z.eval ρ) (κ.eval ρ) (a.eval ρ) (p.eval ρ) v := by
    simpa only [η,rt_lift_eval_l,values] using saved
  have target : Formula.satisfies η (Formula.extensionalEq (cl_saved_slot_m 18) (rt_lift_m 19 J)) ↔
      v 18 = J.eval ρ := by
    simpa only [η,cl_saved_slot_eval_l,rt_lift_eval_l] using
      Formula.satisfies_extensionalEq_iff_eq K.1 η (cl_saved_slot_m 18) (rt_lift_m 19 J)
  exact (Formula.satisfies_conj_iff ..).trans (and_congr (check.trans (cl_record0_iff_l K))
    ((Formula.satisfies_conj_iff ..).trans (and_congr target Iff.rfl)))

private noncomputable def cl_limit_counted_m {d} (D ω p : Term d) : Formula 1 d :=
  .existsMem D (.existsMem D.weaken (kc_cover_m ω.weaken.weaken (.bound 1) .newest p.weaken.weaken))

private theorem cl_limit_counted_delta_l {d} (D ω p : Term d) :
    (cl_limit_counted_m D ω p).IsDelta0 :=
  .existsMem _ (.existsMem _ (kc_cover_delta_l ..))

private theorem cl_limit_counted_closed_l {d} (D ω p : Term d)
    (hD : D.freeSupport = []) (hω : ω.freeSupport = []) (hp : p.freeSupport = []) :
    (cl_limit_counted_m D ω p).FreeClosed :=
  ⟨⟨rfl,by simpa using hD⟩,⟨rfl,by simpa using hD⟩,
    kc_cover_m_freeClosed _ _ _ _ (by simpa using hω) rfl rfl (by simpa using hp)⟩

private theorem cl_limit_counted_sat_l (ext : Extensional M) {d} (ρ : Env M d) (D ω p : Term d) :
    Formula.satisfies ρ (cl_limit_counted_m D ω p) ↔ Kh_counted_in_d (D.eval ρ) (ω.eval ρ) (p.eval ρ) := by
  simp only [cl_limit_counted_m,Formula.satisfies_existsMem_iff,kc_cover_sat_l ext,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,Term.eval_bound_one_push,Term.eval_bound_zero_push]
  rfl

private noncomputable def cl_limit_archive_table_m {d} (D ω z κ a J E : Term d) : Formula 1 d :=
  .forallMem ω (.existsMem D.weaken (.conj (rd_entry0_m (.bound 1) .newest E.weaken.weaken)
    (.conj (cl_limit_counted_m D.weaken.weaken ω.weaken.weaken .newest)
      (cl_saved_with_m D.weaken.weaken ω.weaken.weaken z.weaken.weaken κ.weaken.weaken
        a.weaken.weaken J.weaken.weaken .newest .truth))))

private theorem cl_limit_archive_table_delta_l {d} (D ω z κ a J E : Term d) :
    (cl_limit_archive_table_m D ω z κ a J E).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (cl_limit_counted_delta_l ..) (cl_saved_with_delta_l _ _ _ _ _ _ _ .truth))))

private theorem cl_limit_archive_table_closed_l {d} (D ω z κ a J E : Term d)
    (hD : D.freeSupport = []) (hω : ω.freeSupport = []) (hz : z.freeSupport = [])
    (hκ : κ.freeSupport = []) (ha : a.freeSupport = []) (hJ : J.freeSupport = []) (hE : E.freeSupport = []) :
    (cl_limit_archive_table_m D ω z κ a J E).FreeClosed := by
  refine ⟨⟨rfl,by simpa using hω⟩,⟨rfl,by simpa using hD⟩,
    rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using hE),
    cl_limit_counted_closed_l _ _ _ (by simpa using hD) (by simpa using hω) rfl,
    cl_saved_with_closed_l _ _ _ _ _ _ _ _ (by simpa using hD) (by simpa using hω) (by simpa using hz)
      (by simpa using hκ) (by simpa using ha) (by simpa using hJ) rfl trivial⟩

private theorem cl_limit_archive_table_sat_l (K : M.Models KP) {d} (ρ : Env M d) (D ω z κ a J E : Term d) :
    Formula.satisfies ρ (cl_limit_archive_table_m D ω z κ a J E) ↔
      ∀ i, M.mem i (ω.eval ρ) → ∃ p, M.mem p (D.eval ρ) ∧ Rd_entry_d i p (E.eval ρ) ∧
        Kh_counted_in_d (D.eval ρ) (ω.eval ρ) p ∧
        Cl_saved_archive_d (D.eval ρ) (ω.eval ρ) (z.eval ρ) (κ.eval ρ) (a.eval ρ) (J.eval ρ) p := by
  simp only [cl_limit_archive_table_m,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff,rd_entry0_sat_l K.1,cl_limit_counted_sat_l K.1,cl_saved_with_sat_l K,
    Formula.satisfies_truth_iff,Definitional.Term.eval_weaken,Definitional.Term.eval_newest,
    Term.eval_bound_one_push,Term.eval_bound_zero_push,and_true,Cl_saved_archive_d]

private noncomputable def cl_limit_seed_m {d} (D ω z κ a J p δ A j : Term d) : Formula 1 d :=
  .existsMem κ (.conj (KP.succ0_m .newest δ.weaken)
    (cl_saved_with_m D.weaken ω.weaken z.weaken κ.weaken a.weaken J.weaken p.weaken
      (.existsMem (rt_lift_m 19 D.weaken) (.conj
        (rd_entry0_m (rt_lift_m 19 (.newest : Term (d+1))).weaken .newest (cl_saved_slot_m 5).weaken)
        (.conj (.mem (rt_lift_m 19 A.weaken).weaken .newest)
          (.conj (.mem (rt_lift_m 19 j.weaken).weaken (rt_lift_m 19 D.weaken).weaken) (.conj
            (it_map0_m (cl_saved_slot_m 4).weaken (rt_lift_m 19 z.weaken).weaken
              (rt_lift_m 19 δ.weaken).weaken (rt_lift_m 19 j.weaken).weaken)
            (rd_entry0_m (cl_saved_slot_m 7).weaken (rt_lift_m 19 δ.weaken).weaken (rt_lift_m 19 j.weaken).weaken))))))))

private theorem cl_limit_seed_delta_l {d} (D ω z κ a J p δ A j : Term d) :
    (cl_limit_seed_m D ω z κ a J p δ A j).IsDelta0 :=
  .existsMem _ (.conj (KP.succ0_delta_l ..) (cl_saved_with_delta_l _ _ _ _ _ _ _
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (.mem ..)
      (.conj (.mem ..) (.conj (it_map0_delta_l ..) (rd_entry0_delta_l ..))))))))

private theorem cl_limit_seed_closed_l {d} (D ω z κ a J p δ A j : Term d)
    (hD : D.freeSupport = []) (hω : ω.freeSupport = []) (hz : z.freeSupport = [])
    (hκ : κ.freeSupport = []) (ha : a.freeSupport = []) (hJ : J.freeSupport = [])
    (hp : p.freeSupport = []) (hδ : δ.freeSupport = []) (hA : A.freeSupport = []) (hj : j.freeSupport = []) :
    (cl_limit_seed_m D ω z κ a J p δ A j).FreeClosed := by
  refine ⟨⟨rfl,by simpa using hκ⟩,KP.succ0_m_freeClosed _ _ rfl (by simpa using hδ),
    cl_saved_with_closed_l _ _ _ _ _ _ _ _ (by simpa using hD) (by simpa using hω) (by simpa using hz)
      (by simpa using hκ) (by simpa using ha) (by simpa using hJ) (by simpa using hp) ?_⟩
  have hd := cl_lift_closed_l 19 (t := D.weaken) (by simpa using hD)
  have zz := cl_lift_closed_l 19 (t := z.weaken) (by simpa using hz)
  have dd := cl_lift_closed_l 19 (t := δ.weaken) (by simpa using hδ)
  have jj := cl_lift_closed_l 19 (t := j.weaken) (by simpa using hj)
  refine_pack ⟨⟨rfl,by simpa using hd⟩,
    rd_entry0_m_freeClosed _ _ _ (by simpa using cl_lift_closed_l 19 (t := (.newest : Term (d+1))) rfl)
      rfl rfl,⟨by simpa using cl_lift_closed_l 19 (t := A.weaken) (by simpa using hA),rfl⟩,
    ⟨by simpa using jj,by simpa using hd⟩,
    it_map0_m_freeClosed _ _ _ _ rfl (by simpa using zz) (by simpa using dd) (by simpa using jj),
    rd_entry0_m_freeClosed _ _ _ rfl (by simpa using dd) (by simpa using jj)⟩

private theorem cl_limit_seed_sat_l (K : M.Models KP) {d} (ρ : Env M d) (D ω z κ a J p δ A j : Term d) :
    Formula.satisfies ρ (cl_limit_seed_m D ω z κ a J p δ A j) ↔
      ∃ s, M.mem s (κ.eval ρ) ∧ M.SuccessorOf s (δ.eval ρ) ∧
        ∃ v : Fin 19 → M.Domain, (∀ i, M.mem (v i) (D.eval ρ)) ∧
          Cl_limit_record_d (ω.eval ρ) (z.eval ρ) (κ.eval ρ) (a.eval ρ) (p.eval ρ) v ∧ v 18 = J.eval ρ ∧
          ∃ U, M.mem U (D.eval ρ) ∧ Rd_entry_d s U (v 5) ∧ M.mem (A.eval ρ) U ∧
            M.mem (j.eval ρ) (D.eval ρ) ∧ It_map_d (v 4) (z.eval ρ) (δ.eval ρ) (j.eval ρ) ∧
              Rd_entry_d (v 7) (δ.eval ρ) (j.eval ρ) := by
  simp only [cl_limit_seed_m,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    KP.succ0_sat_l K.1,cl_saved_with_sat_l K,rd_entry0_sat_l K.1,Formula.satisfies_mem_iff,
    it_map0_sat_l K.1,it_map0_iff_l,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,rt_lift_eval_l,cl_saved_slot_eval_l]

/-- 条件码、目标高度、全族已有末档案和指定后继滤子均可用同一个有界公式检查。 -/
noncomputable def cl_limit_step_data_m {d} (ω z ξ E p δ A j q D J a κ : Term d) : Formula 1 d :=
  .conj (rt_tuple0_m (fun i : Fin 3 => [D,J,a].get i) q)
    (.conj (cl_upper_height_m D ω κ) (.conj (.mem ξ κ)
      (.conj (cl_limit_archive_table_m D ω z κ a J E) (cl_limit_seed_m D ω z κ a J p δ A j))))

theorem cl_limit_step_data_delta_l {d} (ω z ξ E p δ A j q D J a κ : Term d) :
    (cl_limit_step_data_m ω z ξ E p δ A j q D J a κ).IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (.conj (cl_height0_delta_l ..) (.conj (.mem ..)
    (.conj (cl_limit_archive_table_delta_l ..) (cl_limit_seed_delta_l ..))))

theorem cl_limit_step_data_closed_l {d} (ω z ξ E p δ A j q D J a κ : Term d)
    (hω : ω.freeSupport = []) (hz : z.freeSupport = []) (hξ : ξ.freeSupport = [])
    (hE : E.freeSupport = []) (hp : p.freeSupport = []) (hδ : δ.freeSupport = []) (hA : A.freeSupport = [])
    (hj : j.freeSupport = [])
    (hq : q.freeSupport = []) (hD : D.freeSupport = []) (hJ : J.freeSupport = []) (ha : a.freeSupport = [])
    (hκ : κ.freeSupport = []) : (cl_limit_step_data_m ω z ξ E p δ A j q D J a κ).FreeClosed :=
  ⟨rt_tuple0_closed_l _ _ (Fin.cases hD (Fin.cases hJ (Fin.cases ha (fun i => i.elim0)))) hq,
    cl_upper_height_m_freeClosed _ _ _ hD hω hκ,⟨hξ,hκ⟩,
    cl_limit_archive_table_closed_l _ _ _ _ _ _ _ hD hω hz hκ ha hJ hE,
    cl_limit_seed_closed_l _ _ _ _ _ _ _ _ _ _ hD hω hz hκ ha hJ hp hδ hA hj⟩

/-- 有界证书读取原三元组和每个根的内部可数档案，且指定档案的第一个滤子包含种子。 -/
noncomputable def Cl_limit_step_data_d (ω z ξ E p δ A j q D J a κ : M.Domain) : Prop :=
  Rt_tuple_d (fun i : Fin 3 => [D,J,a].get i) q ∧ Cl_upper_height_d D ω κ ∧ M.mem ξ κ ∧
  (∀ i, M.mem i ω → ∃ r, M.mem r D ∧ Rd_entry_d i r E ∧ Kh_counted_in_d D ω r ∧
    Cl_saved_archive_d D ω z κ a J r) ∧
  ∃ s, M.mem s κ ∧ M.SuccessorOf s δ ∧ ∃ v : Fin 19 → M.Domain,
    (∀ i, M.mem (v i) D) ∧ Cl_limit_record_d ω z κ a p v ∧ v 18 = J ∧
    ∃ U, M.mem U D ∧ Rd_entry_d s U (v 5) ∧ M.mem A U ∧
      M.mem j D ∧ It_map_d (v 4) z δ j ∧ Rd_entry_d (v 7) δ j

theorem cl_limit_step_data_sat_l (K : M.Models KP) {d} (ρ : Env M d) (ω z ξ E p δ A j q D J a κ : Term d) :
    Formula.satisfies ρ (cl_limit_step_data_m ω z ξ E p δ A j q D J a κ) ↔
      Cl_limit_step_data_d (ω.eval ρ) (z.eval ρ) (ξ.eval ρ) (E.eval ρ) (p.eval ρ) (δ.eval ρ)
        (A.eval ρ) (j.eval ρ) (q.eval ρ) (D.eval ρ) (J.eval ρ) (a.eval ρ) (κ.eval ρ) := by
  have ar : (fun i : Fin 3 => ([D,J,a].get i).eval ρ) =
      (fun i : Fin 3 => [D.eval ρ,J.eval ρ,a.eval ρ].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have tag := rt_tuple0_sat_l K.1 ρ (fun i : Fin 3 => [D,J,a].get i) q
  rw [ar] at tag
  simp only [cl_limit_step_data_m,Cl_limit_step_data_d,Formula.satisfies_conj_iff,tag,
    cl_upper_height_sat_l K,Formula.satisfies_mem_iff,cl_limit_archive_table_sat_l K,cl_limit_seed_sat_l K]

end YesMetaZFC.SetTheory.Pmax
