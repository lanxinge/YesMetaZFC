import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveReindex

/-! # 完整坏档案的一阶存在谓词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private noncomputable def il_archive_slot_m {d} (H a x : Term d) : Option (Term d × Term d) → Formula 1 d
  | none => rd_entry0_m a x H
  | some (E,k) => Formula.existsMem E (.conj
      (rd_entry0_m .newest a.weaken k.weaken) (rd_entry0_m .newest x.weaken H.weaken))

private noncomputable def il_archive_slot_d (H a x : M.Domain) : Option (M.Domain × M.Domain) → Prop
  | none => Rd_entry_d a x H
  | some (E,k) => ∃ i, M.mem i E ∧ Rd_entry_d i a k ∧ Rd_entry_d i x H

private theorem il_archive_slot_closed_l {d} (H a x : Term d) (c : Option (Term d × Term d))
    (hH : H.freeSupport = []) (ha : a.freeSupport = []) (hx : x.freeSupport = [])
    (hc : ∀ E k, c = some (E,k) → E.freeSupport = [] ∧ k.freeSupport = []) :
    (il_archive_slot_m H a x c).FreeClosed := by
  rcases c with _ | ⟨E,k⟩
  · exact rd_entry0_m_freeClosed _ _ _ ha hx hH
  · obtain_dep ⟨hE,hk⟩ := hc E k rfl
    exact ⟨⟨rfl,by simpa using hE⟩,rd_entry0_m_freeClosed _ _ _ rfl (by simpa using ha) (by simpa using hk),
      rd_entry0_m_freeClosed _ _ _ rfl (by simpa using hx) (by simpa using hH)⟩

private theorem il_archive_slot_sat_l (ext : Extensional M) {d} (ρ : Env M d) (H a x : Term d)
    (c : Option (Term d × Term d)) :
    Formula.satisfies ρ (il_archive_slot_m H a x c) ↔
      il_archive_slot_d (H.eval ρ) (a.eval ρ) (x.eval ρ) (c.map (Prod.map (·.eval ρ) (·.eval ρ))) := by
  rcases c with _ | ⟨E,k⟩
  · exact rd_entry0_sat_l ext ρ a x H
  · simp only [il_archive_slot_m,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l ext,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    rfl

private noncomputable def il_archive_slots_m {d} (H : Term d) (v : Fin 22 → Term d) (c : Option (Term d × Term d)) :
    List (Fin 22 × Term d) → Formula 1 d
  | [] => .truth
  | q :: qs => .conj (il_archive_slot_m H q.2 (v q.1) c) (il_archive_slots_m H v c qs)

private theorem il_archive_slots_closed_l {d} (H : Term d) (v : Fin 22 → Term d) (c : Option (Term d × Term d))
    (hH : H.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) (qs : List (Fin 22 × Term d))
    (hc : ∀ E k, c = some (E,k) → E.freeSupport = [] ∧ k.freeSupport = [])
    (hq : ∀ q ∈ qs, q.2.freeSupport = []) : (il_archive_slots_m H v c qs).FreeClosed := by
  induction qs with
  | nil => trivial
  | cons q qs ih =>
    exact ⟨il_archive_slot_closed_l H q.2 (v q.1) c hH (hq q (.head _)) (hv q.1) hc,
      ih (fun q h => hq q (.tail _ h))⟩

private theorem il_archive_slots_sat_l (ext : Extensional M) {d} (ρ : Env M d) (H : Term d)
    (v : Fin 22 → Term d) (c : Option (Term d × Term d)) (qs : List (Fin 22 × Term d)) :
    Formula.satisfies ρ (il_archive_slots_m H v c qs) ↔
      ∀ q ∈ qs, il_archive_slot_d (H.eval ρ) (q.2.eval ρ) ((v q.1).eval ρ)
        (c.map (Prod.map (·.eval ρ) (·.eval ρ))) := by
  induction qs with
  | nil => simp only [il_archive_slots_m,Formula.satisfies_truth_iff,List.not_mem_nil,forall_false,implies_true]
  | cons q qs ih => rw [il_archive_slots_m,Formula.satisfies_conj_iff,il_archive_slot_sat_l ext,ih,List.forall_mem_cons]

private noncomputable def il_archive_values_m {d} (D R H : Term d) (c : Option (Term d × Term d))
    (fixed : List (Fin 22 × Term d)) : Formula 1 d :=
  let v (i : Fin 23) : Term (d+23) := .bound (i.castAdd d |>.cast (Nat.add_comm _ _))
  rt_bexists_m 23 D (.conj (il_bad_number_m (rt_lift_m 23 D) (rt_lift_m 23 R)
    (v (Fin.last 22)) (fun i => v i.castSucc))
    (il_archive_slots_m (rt_lift_m 23 H) (fun i => v i.castSucc)
      (c.map (Prod.map (rt_lift_m 23) (rt_lift_m 23)))
      (fixed.map (fun q => (q.1,rt_lift_m 23 q.2)))))

private theorem il_archive_values_sat_l (ext : Extensional M) (K : kpair_convention_l.Interpretation M)
    {d} (ρ : Env M d) (D R H : Term d) (c : Option (Term d × Term d)) (fixed : List (Fin 22 × Term d)) :
    Formula.satisfies ρ (il_archive_values_m D R H c fixed) ↔
      ∃ v : Fin 23 → M.Domain, (∀ i, M.mem (v i) (D.eval ρ)) ∧
        Il_bad_number_d K (D.eval ρ) (R.eval ρ) (v (Fin.last 22)) (fun i => v i.castSucc) ∧
        ∀ q ∈ fixed, il_archive_slot_d (H.eval ρ) (q.2.eval ρ) (v q.1.castSucc)
          (c.map (Prod.map (·.eval ρ) (·.eval ρ))) := by
  refine (rt_bexists_sat_l ρ D _).trans (exists_congr fun a => and_congr_right fun _ => ?_)
  have coord (i : Fin 23) :
      (Term.bound (i.castAdd d |>.cast (Nat.add_comm _ _))).eval (rt_push_d ρ 23 a) = a i :=
    rt_push_new_l ρ a i
  refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
  · simpa only [coord,rt_lift_eval_l] using
      il_bad_number_sat_l ext K (rt_push_d ρ 23 a) (rt_lift_m 23 D) (rt_lift_m 23 R)
        (.bound ((Fin.last 22).castAdd d |>.cast (Nat.add_comm _ _)))
        (fun i => .bound (i.castSucc.castAdd d |>.cast (Nat.add_comm _ _)))
  · refine (il_archive_slots_sat_l ext ..).trans ?_
    cases c <;> simp only [List.forall_mem_map,coord,Option.map_none,Option.map_some,Prod.map,rt_lift_eval_l]

private noncomputable def il_archive_body_m {d} (ω P I J E S D R F H : Term d)
    (c : Option (Term d × Term d)) (fixed : List (Fin 22 × Term d)) : Formula 1 d :=
  .conj (Formula.subset D ω) (.conj (Formula.subset R P) (.conj (wc_ext_m D R)
    (.conj (il_rank_num_m D R I J F) (.conj (il_anchor0_m E S D R H) (il_archive_values_m D R H c fixed)))))

private noncomputable def il_archive_core_m {d} (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d)) : Formula 1 d :=
  rt_exists_m 4 (il_archive_body_m (rt_lift_m 4 ω) (rt_lift_m 4 P) (rt_lift_m 4 I) (rt_lift_m 4 J)
    (rt_lift_m 4 E) (rt_lift_m 4 S) (.bound 0) (.bound 1) (.bound 2) (.bound 3) none
    (fixed.map (fun q => (q.1,rt_lift_m 4 q.2))))

private theorem il_archive_core_closed_l {d} (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d))
    (w0 : ω.freeSupport = []) (p0 : P.freeSupport = []) (i0 : I.freeSupport = [])
    (j0 : J.freeSupport = []) (e0 : E.freeSupport = []) (s0 : S.freeSupport = [])
    (atFixed : ∀ q ∈ fixed, q.2.freeSupport = []) : (il_archive_core_m ω P I J E S fixed).FreeClosed := by
  have lift {d n} {t : Term d} (h : t.freeSupport = []) : (rt_lift_m n t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  apply (rt_exists_closed_l _).mpr
  refine_pack ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift w0⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift p0⟩,wc_ext_m_freeClosed _ _ rfl rfl,
    il_rank_num_m_freeClosed _ _ _ _ _ rfl rfl (lift i0) (lift j0) rfl,
    il_anchor0_m_freeClosed _ _ _ _ _ (lift e0) (lift s0) rfl rfl rfl,?_⟩
  refine rt_bexists_closed_l _ _ rfl ⟨il_bad_number_closed_l _ _ _ _ rfl rfl rfl (fun _ => rfl),?_⟩
  refine il_archive_slots_closed_l _ _ none rfl (fun _ => rfl) _ (by intro _ _ eq; cases eq) fun q hq => ?_
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact lift (lift (atFixed v hv))

private theorem il_archive_core_sat_l (ext : Extensional M) (K : kpair_convention_l.Interpretation M)
    {d} (ρ : Env M d) (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d))
    (inh : ∃ z, M.mem z (ω.eval ρ)) (typed : ∀ q ∈ fixed, M.mem (q.2.eval ρ) (E.eval ρ)) :
    Formula.satisfies ρ (il_archive_core_m ω P I J E S fixed) ↔
      Il_bad_archive_d K (ω.eval ρ) (P.eval ρ) (I.eval ρ) (J.eval ρ) (E.eval ρ) (S.eval ρ)
        (fixed.attach.map (fun q => (q.val.1,⟨q.val.2.eval ρ,typed q.val q.property⟩))) := by
  let out : List (Fin 22 × {x : M.Domain // M.mem x (E.eval ρ)}) :=
    fixed.attach.map (fun q => (q.val.1,⟨q.val.2.eval ρ,typed q.val q.property⟩))
  have body (a : Fin 4 → M.Domain) :
      Formula.satisfies (rt_push_d ρ 4 a)
        (il_archive_body_m (rt_lift_m 4 ω) (rt_lift_m 4 P) (rt_lift_m 4 I) (rt_lift_m 4 J)
          (rt_lift_m 4 E) (rt_lift_m 4 S) (.bound 0) (.bound 1) (.bound 2) (.bound 3) none
          (fixed.map (fun q => (q.1,rt_lift_m 4 q.2)))) ↔
      M.MemberSubset (a 0) (ω.eval ρ) ∧ M.MemberSubset (a 1) (P.eval ρ) ∧ Wc_ext_d (a 0) (a 1) ∧
      Il_rank_num_d (a 0) (a 1) (I.eval ρ) (J.eval ρ) (a 2) ∧
      Il_anchor0_d (E.eval ρ) (S.eval ρ) (a 0) (a 1) (a 3) ∧
      ∃ v : Fin 23 → M.Domain, (∀ i, M.mem (v i) (a 0)) ∧
        Il_bad_number_d K (a 0) (a 1) (v (Fin.last 22)) (fun i => v i.castSucc) ∧
        ∀ q ∈ fixed, Rd_entry_d (q.2.eval ρ) (v q.1.castSucc) (a 3) := by
    simp only [il_archive_body_m,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,
      wc_ext_sat_l ext,il_rank_num_sat_l ext,il_anchor0_sat_l ext,il_archive_values_sat_l ext K,
      List.forall_mem_map,rt_lift_eval_l]
    rfl
  refine (rt_exists_sat_l ρ _).trans ⟨?_,?_⟩
  · rintro ⟨a,ha⟩
    obtain_dep ⟨dw,rp,he,hr,hh,v,vd,bad,atFixed⟩ := (body a).mp ha
    obtain_dep ⟨z,zw⟩ := inh
    let e : Rt_env (ω.eval ρ) 23 := Fin.lastCases ⟨z,zw⟩ (fun i => ⟨v i,dw _ (vd i)⟩)
    have atIndex (i : Fin 23) : (e i.castSucc).val = v i := by simp only [e,Fin.lastCases_castSucc]
    refine_pack ⟨a 0,a 1,e,dw,rp,fun i => (atIndex i).symm ▸ vd i,?_,he,⟨a 2,hr⟩,a 3,hh,?_⟩
    · simpa only [atIndex] using bad
    · intro q hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show q ∈ out from hq)
      simpa only [atIndex] using atFixed p.val p.property
  · rintro ⟨D,R,e,dw,rp,types,bad,he,⟨F,hF⟩,H,hH,atFixed⟩
    let a (i : Fin 4) : M.Domain := [D,R,F,H].get i
    refine ⟨a,(body a).mpr ⟨dw,rp,he,hF,hH,fun i => (e i.castSucc).val,types,bad,?_⟩⟩
    intro q hq
    let x : {q // q ∈ fixed} := ⟨q,hq⟩
    exact atFixed (q.1,⟨q.2.eval ρ,typed q hq⟩) (List.mem_map.mpr ⟨x,List.mem_attach _ x,rfl⟩)

private noncomputable def il_archive_inputs_m {d} (E : Term d) : List (Fin 22 × Term d) → Formula 1 d
  | [] => .truth
  | q :: qs => .conj (.mem q.2 E) (il_archive_inputs_m E qs)

private theorem il_archive_inputs_closed_l {d} (E : Term d) (e0 : E.freeSupport = [])
    (fixed : List (Fin 22 × Term d)) (atFixed : ∀ q ∈ fixed, q.2.freeSupport = []) :
    (il_archive_inputs_m E fixed).FreeClosed := by
  induction fixed with
  | nil => trivial
  | cons q qs ih =>
    exact ⟨⟨atFixed q (.head _),e0⟩,ih (fun q h => atFixed q (.tail _ h))⟩

private theorem il_archive_inputs_sat_l {d} (ρ : Env M d) (E : Term d)
    (fixed : List (Fin 22 × Term d)) :
    Formula.satisfies ρ (il_archive_inputs_m E fixed) ↔ ∀ q ∈ fixed, M.mem (q.2.eval ρ) (E.eval ρ) := by
  induction fixed with
  | nil => simp only [il_archive_inputs_m,Formula.satisfies_truth_iff,List.not_mem_nil,forall_false,implies_true]
  | cons q qs ih =>
    rw [il_archive_inputs_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ih,List.forall_mem_cons]

/-- 一阶公式检验输入编号的类型。四个无界见证是载体、边、秩图和匹配图，
    根的二十三个槽位在候选载体上有界选取。 -/
noncomputable def il_archive_m {d} (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d)) : Formula 1 d :=
  .conj (Formula.existsMem ω .truth) (.conj (il_archive_inputs_m E fixed)
    (il_archive_core_m ω P I J E S fixed))

theorem il_archive_closed_l {d} (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d))
    (w0 : ω.freeSupport = []) (p0 : P.freeSupport = []) (i0 : I.freeSupport = [])
    (j0 : J.freeSupport = []) (e0 : E.freeSupport = []) (s0 : S.freeSupport = [])
    (atFixed : ∀ q ∈ fixed, q.2.freeSupport = []) : (il_archive_m ω P I J E S fixed).FreeClosed :=
  ⟨⟨⟨rfl,by simpa using w0⟩,trivial⟩,il_archive_inputs_closed_l E e0 fixed atFixed,
    il_archive_core_closed_l ω P I J E S fixed w0 p0 i0 j0 e0 s0 atFixed⟩

theorem il_archive_sat_l (ext : Extensional M) (K : kpair_convention_l.Interpretation M)
    {d} (ρ : Env M d) (ω P I J E S : Term d) (fixed : List (Fin 22 × Term d)) :
    Formula.satisfies ρ (il_archive_m ω P I J E S fixed) ↔
      (∃ z, M.mem z (ω.eval ρ)) ∧
        ∃ typed : ∀ q ∈ fixed, M.mem (q.2.eval ρ) (E.eval ρ),
          Il_bad_archive_d K (ω.eval ρ) (P.eval ρ) (I.eval ρ) (J.eval ρ) (E.eval ρ) (S.eval ρ)
            (fixed.attach.map (fun q => (q.val.1,⟨q.val.2.eval ρ,typed q.val q.property⟩))) := by
  have inhabited : Formula.satisfies ρ (Formula.existsMem ω .truth) ↔ ∃ z, M.mem z (ω.eval ρ) := by
    simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_truth_iff,and_true]
  refine (Formula.satisfies_conj_iff ..).trans ((and_congr inhabited Iff.rfl).trans ?_)
  apply and_congr_right
  intro inh
  refine (Formula.satisfies_conj_iff ..).trans ⟨?_,?_⟩
  · rintro ⟨h,core⟩
    have typed := (il_archive_inputs_sat_l ρ E fixed).mp h
    exact ⟨typed,(il_archive_core_sat_l ext K ρ ω P I J E S fixed inh typed).mp core⟩
  · rintro ⟨typed,archive⟩
    exact ⟨(il_archive_inputs_sat_l ρ E fixed).mpr typed,
      (il_archive_core_sat_l ext K ρ ω P I J E S fixed inh typed).mpr archive⟩

private noncomputable def il_param_body_m {d} (ω P θ A : Term d) (want : List (Fin 22 × Term d)) : Formula 1 (d+10) :=
  .conj (Formula.subset (.bound 4) (rt_lift_m 10 ω))
    (.conj (Formula.subset (.bound 7) (rt_lift_m 10 ω))
    (.conj (wc_iso_m (.bound 4) (.bound 5) (rt_lift_m 10 θ) (.bound 6))
    (.conj (wc_iso_m (.bound 7) (.bound 8) (rt_lift_m 10 A) (.bound 9))
    (il_archive_body_m (rt_lift_m 10 ω) (rt_lift_m 10 P) (.bound 4) (.bound 5)
      (.bound 7) (.bound 8) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (some (.bound 7,.bound 9)) (want.map (fun q => (q.1,rt_lift_m 10 q.2)))))))

/-- 力迫正文只取原集合值为参数。秩域和原参数集的数字副本各自有实际见证，
    固定槽位通过参数副本回读原集合。 -/
noncomputable def il_param_archive_m {d} (ω P θ A : Term d) (want : List (Fin 22 × Term d)) : Formula 1 d :=
  .conj (Formula.existsMem ω .truth) (rt_exists_m 10 (il_param_body_m ω P θ A want))

theorem il_param_archive_closed_l {d} (ω P θ A : Term d) (want : List (Fin 22 × Term d))
    (hw : ω.freeSupport = []) (hp : P.freeSupport = []) (ht : θ.freeSupport = [])
    (ha : A.freeSupport = []) (fixed : ∀ q ∈ want, q.2.freeSupport = []) :
    (il_param_archive_m ω P θ A want).FreeClosed := by
  have lift {d n} {t : Term d} (h : t.freeSupport = []) : (rt_lift_m n t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  refine ⟨⟨⟨rfl,by simpa using hw⟩,trivial⟩,(rt_exists_closed_l _).mpr ?_⟩
  refine_pack ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift hw⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift hw⟩,
    wc_iso_m_freeClosed _ _ _ _ rfl rfl (lift ht) rfl,wc_iso_m_freeClosed _ _ _ _ rfl rfl (lift ha) rfl,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift hw⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,lift hp⟩,wc_ext_m_freeClosed _ _ rfl rfl,
    il_rank_num_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    il_anchor0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,?_⟩
  refine rt_bexists_closed_l _ _ rfl ⟨il_bad_number_closed_l _ _ _ _ rfl rfl rfl (fun _ => rfl),?_⟩
  refine il_archive_slots_closed_l _ _ _ rfl (fun _ => rfl) _ (by intro _ _ eq; cases eq; exact ⟨rfl,rfl⟩)
    fun q hq => ?_
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact lift (lift (fixed y hy))

theorem il_param_archive_sat_l (ext : Extensional M) (K : kpair_convention_l.Interpretation M)
    {d} (ρ : Env M d) (ω P θ A : Term d) (want : List (Fin 22 × Term d)) :
    Formula.satisfies ρ (il_param_archive_m ω P θ A want) ↔
      (∃ z, M.mem z (ω.eval ρ)) ∧
        Il_param_archive_d K (ω.eval ρ) (P.eval ρ) (θ.eval ρ) (A.eval ρ)
          (want.map (fun q => (q.1,q.2.eval ρ))) := by
  have inh : Formula.satisfies ρ (Formula.existsMem ω .truth) ↔ ∃ z, M.mem z (ω.eval ρ) := by
    simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_truth_iff,and_true]
  refine (Formula.satisfies_conj_iff ..).trans ((and_congr inh Iff.rfl).trans
    (and_congr_right fun ⟨z,zw⟩ => (rt_exists_sat_l ρ _).trans ?_))
  have body (a : Fin 10 → M.Domain) : Formula.satisfies (rt_push_d ρ 10 a)
      (il_param_body_m ω P θ A want) ↔
      M.MemberSubset (a 4) (ω.eval ρ) ∧ M.MemberSubset (a 7) (ω.eval ρ) ∧
      Wc_iso_d (a 4) (a 5) (θ.eval ρ) (a 6) ∧ Wc_iso_d (a 7) (a 8) (A.eval ρ) (a 9) ∧
      M.MemberSubset (a 0) (ω.eval ρ) ∧ M.MemberSubset (a 1) (P.eval ρ) ∧ Wc_ext_d (a 0) (a 1) ∧
      Il_rank_num_d (a 0) (a 1) (a 4) (a 5) (a 2) ∧ Il_anchor0_d (a 7) (a 8) (a 0) (a 1) (a 3) ∧
      ∃ v : Fin 23 → M.Domain, (∀ i, M.mem (v i) (a 0)) ∧
        Il_bad_number_d K (a 0) (a 1) (v (Fin.last 22)) (fun i => v i.castSucc) ∧
        ∀ q ∈ want, ∃ i, M.mem i (a 7) ∧ Rd_entry_d i (q.2.eval ρ) (a 9) ∧ Rd_entry_d i (v q.1.castSucc) (a 3) := by
    simp only [il_param_body_m,il_archive_body_m,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,wc_iso_sat_l ext,
      wc_ext_sat_l ext,il_rank_num_sat_l ext,il_anchor0_sat_l ext,il_archive_values_sat_l ext K,
      List.forall_mem_map,rt_lift_eval_l,Option.map_some,Prod.map]
    rfl
  constructor
  · rintro ⟨a,ha⟩
    obtain_dep ⟨iw,ew,rank,ref,dw,rp,he,hr,hh,v,vd,bad,fixed⟩ := (body a).mp ha
    let e : Rt_env (ω.eval ρ) 23 := Fin.lastCases ⟨z,zw⟩ (fun i => ⟨v i,dw _ (vd i)⟩)
    have atIndex (i : Fin 23) : (e i.castSucc).val = v i := by simp only [e,Fin.lastCases_castSucc]
    refine_pack ⟨a 4,a 5,a 6,a 7,a 8,a 9,iw,ew,rank,ref,a 0,a 1,e,dw,rp,
      fun i => (atIndex i).symm ▸ vd i,?_,he,⟨a 2,hr⟩,a 3,hh,?_⟩
    · simpa only [atIndex] using bad
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      simpa only [atIndex] using fixed x hx
  · rintro ⟨I,J,h,E,S,k,iw,ew,rank,ref,D,R,e,dw,rp,typed,bad,he,⟨F,hF⟩,H,hH,fixed⟩
    let a (i : Fin 10) : M.Domain := [D,R,F,H,I,J,h,E,S,k].get i
    refine ⟨a,(body a).mpr ⟨iw,ew,rank,ref,dw,rp,he,hF,hH,fun i => (e i.castSucc).val,typed,bad,?_⟩⟩
    exact fun q hq => fixed _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

end YesMetaZFC.SetTheory.Pmax
