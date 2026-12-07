import YesMetaZFC.SetTheory.Pmax.Closure.NameLimitPrefix

/-! # 从极限行表的实际原根腿取得行内可数的指定正集像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

private noncomputable def cl_prefix_seed_slot_m (i : Fin 19) : Term (8+19) :=
  .bound (i.castAdd 8 |>.cast (Nat.add_comm _ _))

private noncomputable def cl_prefix_seed_body_l : Formula 1 8 :=
  rt_bexists_m 19 (.bound 1)
    (.conj (cl_record0_m (rt_lift_m 19 (.bound 2)) (rt_lift_m 19 (.bound 3)) (rt_lift_m 19 (.bound 4))
      (rt_lift_m 19 (.bound 5)) (rt_lift_m 19 (.bound 6)) cl_prefix_seed_slot_m)
      (rd_entry0_m (rt_lift_m 19 (.bound 7)) (rt_lift_m 19 (.bound 0)) (cl_prefix_seed_slot_m 14)))

private theorem cl_prefix_seed_closed_l : cl_prefix_seed_body_l.FreeClosed :=
  rt_bexists_closed_l _ _ rfl ⟨cl_record0_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl (fun _ => rfl),
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem cl_prefix_seed_delta_l : cl_prefix_seed_body_l.IsDelta0 :=
  rt_bexists_delta_l _ (.conj (cl_record0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def cl_prefix_seed_form_l : Kh_form_m 6 :=
  .existsE (.existsE (Kh_form_m.of_formula_l cl_prefix_seed_body_l cl_prefix_seed_closed_l))

private theorem cl_prefix_seed_truth_l (k : M.Models KP) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (v : Fin 6 → M.Domain) (own : ∀ j, P (v j)) :
    Kh_truth_d A P cl_prefix_seed_form_l v ↔
      ∃ T, P T ∧ ∃ S, P S ∧ ∃ w : Fin 19 → M.Domain, (∀ j, M.mem (w j) T) ∧
        Cl_limit_record_d (v 0) (v 1) (v 2) (v 3) (v 4) w ∧ Rd_entry_d (v 5) S (w 14) := by
  change (∃ T, P T ∧ ∃ S, P S ∧
    Kh_truth_d A P (Kh_form_m.of_formula_l cl_prefix_seed_body_l cl_prefix_seed_closed_l)
      (Fin.cases S (Fin.cases T v))) ↔ _
  refine exists_congr fun T => and_congr_right fun t => exists_congr fun S => and_congr_right fun s => ?_
  let q : Fin 8 → M.Domain := Fin.cases S (Fin.cases T v)
  let ρ : Env M 8 := ⟨q,fun _ => S⟩
  refine (kh_delta0_truth_l k.1 A tr cl_prefix_seed_body_l cl_prefix_seed_closed_l cl_prefix_seed_delta_l
    q (Fin.cases s (Fin.cases t own)) s).trans ((rt_bexists_sat_l ρ _ _).trans ?_)
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have slot (i : Fin 19) : (cl_prefix_seed_slot_m i).eval (rt_push_d ρ 19 w) = w i :=
    rt_push_new_l ρ w i
  have slots : (fun i => (cl_prefix_seed_slot_m i).eval (rt_push_d ρ 19 w)) = w := funext slot
  refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
  · rw [cl_record0_sat_l k,rt_lift_eval_l,rt_lift_eval_l,rt_lift_eval_l,rt_lift_eval_l,rt_lift_eval_l,slots]
    exact cl_record0_iff_l k
  · rw [rd_entry0_sat_l k.1,rt_lift_eval_l,rt_lift_eval_l,slot]
    rfl

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 旧根中的正集沿实际原根腿送到极限行。C3 找到同一个像及其行内可数证书。 -/
theorem Co_prepared_q_d.name_limit_seed_l {ω Ω A z X p₀ u x H δ a E F N J V i p Y L B : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (rows : Cl_limit_row_table_d CM ω Ω z δ a E F N J V)
    (archives : ∀ i r, Rd_entry_d i r F → M.mem r V)
    (ef : M.IsSetFunction I E) (ip : Rd_entry_d i p E)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
    (P : Co_pmax_condition_d Z ω Ω z p) (bD : M.mem B P.D) (positive : Id_pos_d P.k.val P.J.val B)
    (eH : Kh_counted_in_d Q.D ω E) (δH : Kh_counted_in_d Q.D ω δ) (aH : Kh_counted_in_d Q.D ω a) :
    ∃ S, Kh_counted_in_d Q.D ω S ∧ M.mem S Y ∧ Id_pos_d δ L S ∧
      ∃ w : Fin 19 → M.Domain, Cl_limit_record_d ω z δ a p w ∧ w 12 = Y ∧ w 15 = L ∧
        Rd_entry_d B S (w 14) ∧ Kh_counted_in_d Q.D ω (w 14) := by
  obtain_dep ⟨p',_,r,w,ip',ir,wr,record,wy,wl⟩ := rows.row i Y L iy il
  have eq := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,_,tip,tr,src,leg,kk,_,jj,_⟩ := cl_limit_record_read_l Z hw P root record
  have map := hist.diagram.elementary z δ (w 14) P.c P.D P.R (w 11) (w 12) (w 13) leg hist.first tip P.src.1 src.1
  obtain_dep ⟨S,sW,bS⟩ := map.1.1.2.2 B bD
  have pos : Id_pos_d δ (w 15) S := ⟨
    (map.subset_l Z hw P.transitive tr P.src src bS kk).mp positive.1,
    fun sj => positive.2 ((map.member_l I Z hw P.src src bS jj).mpr sj)⟩
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have limΩ := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨o,o0,ow⟩ := hw.1.1
  have oz := Z.1.eq_of_same_members o z fun y => iff_of_false (o0 y) (zero y)
  subst o
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z ow) zero
  obtain_dep ⟨q,code⟩ := Q.code
  let R := Q.condition_l CM (p := q) code
  have wk := (smem_member_l I Q.src.1 Q.src.2 Q.w Q.k).mp (cl_omega_below_hartogs_l Q.kpD Q.omega Q.height)
  have wκ : M.mem ω Q.k.val := Eq.mp (congrArg (fun t => M.mem t Q.k.val) Q.omega_eq) wk
  have ωH := co_below_height_counted_l CM R wκ
  obtain_dep ⟨t,tag,te⟩ := ip
  obtain_dep ⟨j,jt,pj⟩ := (kpair_union_l M tag p).mpr (.inr rfl)
  have pH := ((eH.transitive_l te).transitive_l jt).transitive_l pj
  obtain_dep ⟨U,uD,g,gD,cov⟩ := pH
  have pD := Rt_tuple_d.members_l P.code cov.1 cov.2.1 0
  have bh : Kh_counted_in_d Q.D ω B := ⟨U,uD,g,gD,cov.1,cov.1 P.D pD B bD,cov.2.2⟩
  let v : Fin 6 → M.Domain := fun j => [ω,z,δ,a,p,B].get j
  have own : ∀ j, Kh_counted_in_d Q.D ω (v j) :=
    Fin.cases ωH (Fin.cases (ωH.transitive_l ow) (Fin.cases δH (Fin.cases aH
      (Fin.cases ⟨U,uD,g,gD,cov⟩ (Fin.cases bh (fun i => i.elim0))))))
  have hc {a} (ha : Kh_counted_in_d Q.D ω a) : Hmem_d I Ω a := by
    obtain_dep ⟨T,_,f,_,cover⟩ := ha
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cover⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr₀ : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have vH : Hmem_d I Ω V := ZF.hmem_of_subset_l I Z limΩ rows.transitive (fun _ h => h) wΩ rows.count
  have inside := Rt_tuple_d.members_l wr rows.transitive (archives i r ir)
  have sH := tr₀ V vH S (rows.transitive (w 12) (inside 12) S sW)
  have ambient := (cl_prefix_seed_truth_l K A tr₀ v (fun j => hc (own j))).mpr
    ⟨V,vH,S,sH,w,inside,record,bS⟩
  obtain_dep ⟨T,tH,S',s',w',own',record',bS'⟩ :=
    (cl_prefix_seed_truth_l K Q.A₀ (fun _ h _ m => h.transitive_l m) v own).mp
      ((elem 6 cl_prefix_seed_form_l v own).mpr ambient)
  obtain_dep ⟨_,_,_,_,_,_,_,_,legEq,_⟩ := cl_limit_record_eq_l Z wf hw zero P root record' record
  have same := map.1.1.1.2 B S' S (legEq ▸ bS') bS
  subst S'
  exact_pack ⟨S,s',wy ▸ sW,wl ▸ pos,w,record,wy,wl,bS,legEq ▸ tH.transitive_l (own' 14)⟩

/-- 原准备行从指定旧根中的正集完成整个极限步。
    对初段每个旧根都保存末档案，且到期旧正集在实际末腿下的像包含共同高度。 -/
theorem Co_prepared_q_d.name_prefix_step_l
    {ω Ω Λ m B₀ K₀ z A H t f g B R X p₀ u x β C i p S₀ : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A B₀) (hH : H_d I Ω H) (zw : M.mem z ω) (tw : M.mem t ω)
    (index : Kc_index_d I ω f g) (ord : Co_pmax_poset_d Z ω Ω z B R)
    (codes : ∀ r s, Rd_entry_d r s R ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b r s t)
    (limβ : M.IsLimitOrdinal β) (βκ : M.mem β Q.k.val)
    (cH : Kh_counted_in_d Q.D ω C) (cf : M.IsSetFunction I C) (cd : M.IsDomainOf I β C)
    (desc : ∀ {i j p q}, M.mem i j → Rd_entry_d i p C → Rd_entry_d j q C →
      p ≠ q ∧ Rd_entry_d q p R)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p)
    (sD : M.mem S₀ P.D) (pos : Id_pos_d P.k.val P.J.val S₀) :
    ∃ δ q, ∃ U : Co_pmax_condition_d Z ω Ω z q, Kh_counted_in_d Q.D ω q ∧
      M.IsLimitOrdinal δ ∧ M.mem δ Q.k.val ∧ M.mem β U.k.val ∧
      (∀ x, M.mem x δ ↔ ∃ j r, Rd_entry_d j r C ∧ ∃ T : Co_pmax_condition_d Z ω Ω z r, M.mem x T.k.val) ∧
      (∀ j r, Rd_entry_d j r C → ∀ T : Co_pmax_condition_d Z ω Ω z r,
        Co_pmax_lt_d Z T U ∧ Cl_saved_archive_d U.D ω z U.k.val U.a.val U.J.val r) ∧
      ∃ w : Fin 19 → M.Domain, (∀ j, M.mem (w j) U.D) ∧ Cl_limit_record_d ω z U.k.val U.a.val p w ∧
        w 18 = U.J.val ∧ ∃ S', Rd_entry_d S₀ S' (w 14) ∧ M.mem δ S' := by
  obtain_dep ⟨E,δ,a,F,N,J,V,eH,ef,ed,zp,lim,δκ,δH,aH,rows,archives,hu,_,later⟩ :=
    Q.name_prefix_rows_l CM wf hw zero hΩ hH ord limβ βκ ip cH cf cd desc
  have zw' := (ed z).mpr ⟨p,zp⟩
  obtain_dep ⟨Y,zy⟩ := (rows.models.2 z).mp zw'
  obtain_dep ⟨L,zl⟩ := (rows.ideals.2 z).mp zw'
  obtain_dep ⟨S,sH,sy,spos,v,prior,_,_,sS,jH⟩ :=
    Q.name_limit_seed_l CM wf hw zero hΩ hH rows archives ef zp zy zl P sD pos eH δH aH
  obtain_dep ⟨q,U,qH,high,lower,s,_,_,w,own,record,ideal,_,j,S',_,_,legδ,_,tail,SS',δS'⟩ :=
    Q.name_limit_step_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc sub hH zw tw index ord codes
      rows ef ed zy zl sy spos zp βκ eH δH sH prior jH
  refine_pack ⟨δ,q,U,qH,lim,δκ,high,hu,?_,w,own,record,ideal,S',?_,δS'⟩
  · intro j r jr T
    obtain_dep ⟨k,b,kb,V,tv⟩ := later j r jr T
    have lt := co_pmax_lt_trans_l CM wf hw zero T V U tv (lower k b kb V).1
    obtain_dep ⟨v,archive,_⟩ := cl_strength_archive_l CM wf hw zero T U lt
    obtain_dep ⟨_,root⟩ := T.row_l Z wf hw
    exact ⟨lt,v,cl_chain_archive_limit_record_l Z hw T U root archive⟩
  · obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    obtain_dep ⟨h,_,_,_,_,leg,_,_,_,_⟩ := cl_limit_record_read_l Z hw P root record
    exact h.diagram.comp z δ U.k.val (v 14) j (w 14) legδ tail leg S₀ S S' sS SS'

end YesMetaZFC.SetTheory.Pmax
