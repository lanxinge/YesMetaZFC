import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 回拉主码的对角缺失

先给主码本身选一个有限序数名字。对角查询用自己的自然数编号作返回值，
同时在同一编号的主码行上查询否定。不同枚举有相同内部长度，且编译后的真值
只依赖所枚举的集合，因此无须给内部有限集合另选规范次序。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_md_enum_d / ra_md_enum_m (n P f) in M using k,k.1 :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n,P,f) ∧ ∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,f) ∧
    ∀ j ∈ n, rd_entry0_sat_l(j,x,f) → Formula.satisfies_extensionalEq_iff_eq(j,i)⟫

private theorem ra_md_enum_delta_l {d} (n P f : Term d) : (ra_md_enum_m n P f).IsDelta0 :=
  .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))))

private theorem Ra_md_enum_d.bij_l (k : M.Models KP) {n P f : M.Domain} (h : Ra_md_enum_d n P f) :
    M.IsSetBijectionFromTo (kp_pair_l k) f n P := by
  have fn := fn0_function_l k h.2.1
  refine ⟨⟨fn,?_⟩,fun x hx => (h.2.2 x hx).imp fun i hi => ⟨hi.1,hi.2.1⟩⟩
  intro i j x ix jx
  obtain_dep ⟨a,_,_,one⟩ := h.2.2 x (fn.output_mem_of_pairMember ix)
  exact (one i (fn.input_mem_of_pairMember ix) ix).trans (one j (fn.input_mem_of_pairMember jx) jx).symm

private theorem ra_md_enum_of_l (Z : M.Models ZF) {ω n P f : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (h : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f n P) : Ra_md_enum_d n P f := by
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  refine ⟨(nat n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw),fn0_of_function_l (ZF.modelsKP Z) h.1.1,?_⟩
  intro x hx
  obtain_dep ⟨i,in',ix⟩ := h.2 x hx
  exact ⟨i,in',ix,fun j _ jx => h.1.2 j i x jx ix⟩

private theorem ra_md_enum_length_l (Z : M.Models ZF) {ω n m P f g : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) (mw : M.mem m ω)
    (hf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f n P)
    (hg : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g m P) : n = m := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have le {n m f g} (f' : M.IsSetBijectionFromTo I f n P) (g' : M.IsSetBijectionFromTo I g m P) : M.CardinalLessOrEqual I n m := by
    obtain_dep ⟨G,inv,_⟩ := ZF.exists_inverseBijectionWithPairs Z I g'
    exact ZF.exists_compositionInjection Z I f'.1 inv.1
  rcases KP.ordinal_trichotomy_l k (ow.mem nw) (ow.mem mw) with e | nm | mn
  · exact e
  · exact (ZF.finite_ordinal_not_le_l I Z hw m mw n nm (le hg hf)).elim
  · exact (ZF.finite_ordinal_not_le_l I Z hw n nw m mn (le hf hg)).elim

variable (k : M.Models KP) in
private set_predicate Ra_md_pack_d / ra_md_pack_m (P n f b s) in M using k,k.1 :=
  ⟪Ra_md_enum_d(n,P,f) ∧ P ⊆ b ∧ (num0_sat_l[0] (b) ∨ ∃ a ∈ P, KP.succ0_sat_l(b,a)) ∧ Ra_fs_append_d(n,f,s,b)⟫

private theorem ra_md_pack_delta_l {d} (P n f b s : Term d) : (ra_md_pack_m P n f b s).IsDelta0 :=
  .conj (ra_md_enum_delta_l ..) (.conj (.atom ..)
    (.conj (.disj (num0_delta_l ..) (.existsMem _ (KP.succ0_delta_l ..))) (ra_fs_append_delta_l ..)))

private theorem Ra_md_pack_d.assignment_l (Z : M.Models ZF) {ω P n f b s ρ m : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ) (small : M.MemberSubset P ρ)
    (nw : M.mem n ω) (nm : M.SuccessorOf m n) (h : Ra_md_pack_d P n f b s) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have br : M.mem b ρ := h.2.2.1.elim (fun e => ra_limit_omega_l Z hw lim b (num_mem_l Z.1 hw e))
    (fun ⟨a,aP,ab⟩ => oc_succ_in_lim_l k lim (small a aP) ab)
  let fn := (h.1.bij_l k).1.1.mono_target_l I small
  obtain_dep ⟨t,ft,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw) nm fn br
  obtain_dep ⟨q,kq⟩ := I.total n b
  have eq := Z.1.eq_of_same_members t s fun x =>
    ((ra_fs_append_of_l k fn.1.1 ft.1.1 app).mem_l kq Z.1 x).trans (h.2.2.2.mem_l kq Z.1 x).symm
  exact eq ▸ ft

private noncomputable def pr_md_body_m : Formula 1 22 :=
  .conj (pr_base_m (.conj (ra_md_pack_m (.bound 20) (.bound 13) (.bound 14) (.bound 15) (.bound 16))
    (.conj (kpair0_m (.bound 17) (.bound 19) (.bound 16))
      (.conj (kpair0_m (.bound 18) (.bound 19) (.bound 17)) (.neg (.mem (.bound 18) (.bound 12)))))))
    (pr_nv_eval_m (fun i => .bound ⟨i.val,by omega⟩) (.bound 12) (.bound 21) (.bound 20))

private noncomputable def pr_md_m : Formula 1 3 := rt_exists_m 7 (rt_exists_m 12 pr_md_body_m)

private theorem pr_md_sigma1_l : Pr_sigma1_d pr_md_m := by
  apply (Pr_sigma1_d.rt_exists_l (n := 7)) ∘ (Pr_sigma1_d.rt_exists_l (n := 12)) ∘ Pr_sigma1_d.bounded
  exact .conj (.pure (.conj (ra_md_pack_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.neg (.mem ..)))))) (pr_nv_eval_delta_l ..)

private theorem pr_md_closed_l : pr_md_m.FreeClosed :=
  (rt_exists_closed_l _).mpr ((rt_exists_closed_l _).mpr
    ⟨pr_base_closed_l _ ⟨ra_md_pack_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      kpair0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl,rfl,rfl⟩,
      pr_nv_eval_closed_l _ _ _ _ (fun _ => rfl) rfl rfl rfl⟩)

private theorem pr_md_read_l (Z : M.Models ZF) {A α c C R L γ : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 3) :
    Formula.satisfies ρ pr_md_m ↔ ∃ Q n f b s t q : {x // M.mem x C},
      Ra_nv_val_d (ZF.modelsKP Z) A C L (ρ.bound 2).val (ρ.bound 1).val Q.val ∧
      Ra_md_pack_d (ρ.bound 1).val n.val f.val b.val s.val ∧
      KPair_d M t.val (ρ.bound 0).val s.val ∧ KPair_d M q.val (ρ.bound 0).val t.val ∧ ¬ M.mem q.val Q.val := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let η (a : Fin 7 → {x // M.mem x C}) := rt_push_d ρ 7 a
  have read (a : Fin 7 → {x // M.mem x C}) (w : Fin 12 → {x // M.mem x C}) :
      Formula.satisfies (rt_push_d (η a) 12 w) pr_md_body_m ↔
        (Ra_md_pack_d (ρ.bound 1).val (a 1).val (a 2).val (a 3).val (a 4).val ∧
          KPair_d M (a 5).val (ρ.bound 0).val (a 4).val ∧
          KPair_d M (a 6).val (ρ.bound 0).val (a 5).val ∧ ¬ M.mem (a 6).val (a 0).val) ∧
        Formula.satisfies (rt_push_d (η a) 12 w) (pr_nv_eval_m (fun i => .bound ⟨i.val,by omega⟩) (.bound 12) (.bound 21) (.bound 20)) := by
    rw [pr_md_body_m,Formula.satisfies_conj_iff,pr_base_sat_l I k hs tr _ _
      (.conj (ra_md_pack_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.neg (.mem ..)))))]
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,ra_md_pack_sat_l k,kpair0_sat_l Z.1,pr_eval_l]
    rfl
  have value (a : Fin 7 → {x // M.mem x C}) := pr_nv_eval_read_l Z oa hC og hL hs (η a) (.bound 0) (.bound 9) (.bound 8)
  simp only [pr_md_m,rt_exists_sat_l]
  constructor
  · rintro ⟨a,w,h⟩
    obtain ⟨⟨pack,kt,kq,no⟩,val⟩ := (read a w).mp h
    exact ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,(value a).mp ⟨w,val⟩,pack,kt,kq,no⟩
  · rintro ⟨Q,n,f,b,s,t,q,val,pack,kt,kq,no⟩
    let a : Fin 7 → {x // M.mem x C} := fun i => [Q,n,f,b,s,t,q].get i
    obtain_dep ⟨w,h⟩ := (value a).mpr val
    exact ⟨a,w,(read a w).mpr ⟨⟨pack,kt,kq,no⟩,h⟩⟩

/-- 第一主码不能属于由其低序数与参数生成的层。 -/
theorem Ra_mc_d.not_mem_of_generated_l (Z : M.Models ZF) {ω A α e Y R ρ u Q : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ Y) (uY : M.mem u Y)
    (code : Ra_mc_d (ZF.modelsKP Z) ω e Y ρ u Q)
    (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ u) : ¬ M.mem Q Y := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hY
  let cl := (ja_value_closed_l K oa hY).1
  have ωρ := ra_limit_omega_l Z hw lim
  have nat y (yw : M.mem y ω) := low y (ωρ y yw)
  obtain_dep ⟨γ,L,og,hL⟩ := ja_order_rep_l Z oa hY
  intro qY
  -- 把主码本身作为一个低序数名字的唯一取值。
  obtain_dep ⟨P,pY,fin,small,val⟩ := gen.name_l Z hw oa hY hs og hL lim low uY qY
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have wo := (ra_order_coherence_l K og hL).2.1
  obtain_dep ⟨v,vw,len⟩ := fin
  obtain_dep ⟨m,F,mw,_,fe⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) vw len
  have bound : ∃ b, M.mem b ρ ∧ M.MemberSubset P b ∧ (Num_d 0 b ∨ ∃ a, M.mem a P ∧ M.SuccessorOf b a) := by
    by_cases ne : ∃ x, M.mem x P
    · obtain_dep ⟨a,ap,mx⟩ := ZF.finite_max_l I Z hw lim.1 ⟨v,vw,len⟩ small ne
      obtain_dep ⟨b,ab⟩ := KP.exists_successor k a
      refine ⟨b,oc_succ_in_lim_l k lim (small a ap) ab,fun x xp => ?_,.inr ⟨a,ap,ab⟩⟩
      exact (ab x).mpr ((mx x xp).elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))
    · obtain_dep ⟨o,oe,ow⟩ := hw.1.1
      exact ⟨o,ωρ o ow,fun x xp => (ne ⟨x,xp⟩).elim,.inl oe⟩
  obtain_dep ⟨d,n,G,r,i,l,hd,iw,lw,ml,compile⟩ := pr_s1_finite_value_l I Z hw mw pr_md_sigma1_l pr_md_closed_l
  obtain_dep ⟨v,vcode⟩ := sc_num_exists_l I Z hw hd.1
  obtain_dep ⟨j,idx⟩ := oc_pair_exists_l I Z ((hw.isOrdinal k).mem (sc_num_natural_l I Z hw vcode)) ((hw.isOrdinal k).mem iw)
  have jr := ωρ j (oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw vcode) iw idx)
  let η : Env N 3 := ⟨fun i => [⟨j,low j jr⟩,⟨P,pY⟩,⟨u,uY⟩].get i,fun _ => ⟨u,uY⟩⟩
  have test {n f b S t q} (pack : Ra_md_pack_d P n f b S) (kt : KPair_d M t j S) (kq : KPair_d M q j t) :
      M.mem q Q ↔ Formula.satisfies η pr_md_m := by
    obtain_dep ⟨ω',hw',nat'⟩ := KPi.exists_omega_l K
    have nw : M.mem n ω := hw'.eq_l Z.1 hw ▸ (nat' n).mpr pack.1.1
    have en := pack.1.bij_l k
    obtain rfl := ra_md_enum_length_l Z hw nw mw en fe
    have fS := pack.assignment_l Z hw lim small mw ml
    have entry : M.mem q Q ↔ Rd_entry_d j t Q :=
      ⟨fun h => ⟨q,kq,h⟩,fun ⟨q',kq',h⟩ => kpair_unique_l M Z.1 kq' kq ▸ h⟩
    refine entry.trans ((code.section_l Z hw kt lw fS iw idx vcode hd).trans ((and_iff_right jr).trans ?_))
    exact compile en.1.1 en.2 pack.2.1 (fS.mono_target_l I low) (fun _ _ => pack.2.2.2.entry_l Z.1) hs tr uY pY ⟨j,low j jr⟩
  have read := pr_md_read_l Z oa hY og hL hs η
  -- 查询自己的编号，证书中的任一枚举都给出同一个真值。
  by_cases sat : Formula.satisfies η pr_md_m
  · obtain_dep ⟨Q',n,f,b,S,t,q,vq,pack,kt,kq,no⟩ := read.mp sat
    exact no (val.unique_l Z hw wo vq ▸ (test pack kt kq).mpr sat)
  · obtain_dep ⟨b,br,cap,tail⟩ := bound
    obtain_dep ⟨S,fS,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem mw) ml (fe.1.1.mono_target_l I small) br
    have pack : Ra_md_pack_d P m F b S :=
      ⟨ra_md_enum_of_l Z hw mw fe,cap,tail,ra_fs_append_of_l k fe.1.1.1.1 fS.1.1 app⟩
    have fY := rd_finite_seq_mem_l Z hw cl (nat m mw) mw (fe.1.1.mono_target_l I fun x xp => tr P pY x xp)
    have sY := rd_finite_seq_mem_l Z hw cl (nat l lw) lw (fS.mono_target_l I low)
    obtain_dep ⟨t,kt⟩ := I.total j S
    have tY := cl .opair j S j (low j jr) sY (low j jr) t (rd_opair_value_l Z.1 kt)
    obtain_dep ⟨q,kq⟩ := I.total j t
    have rY := cl .opair j t j (low j jr) tY (low j jr) q (rd_opair_value_l Z.1 kq)
    exact sat (read.mpr ⟨⟨Q,qY⟩,⟨m,nat m mw⟩,⟨F,fY⟩,⟨b,low b br⟩,⟨S,sY⟩,⟨t,tY⟩,⟨q,rY⟩,
      val,pack,kt,kq,fun h => sat ((test pack kt kq).mp h)⟩)

end YesMetaZFC.SetTheory.InnerModel
