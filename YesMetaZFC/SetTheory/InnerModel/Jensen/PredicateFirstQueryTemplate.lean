import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeIndex
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneSetQueryCertificate
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin

/-! # 第一主码的固定矩阵查询

固定矩阵只编译一次。任意长度的有限序数集使用带根表的值集测试恢复，
并在实际主码中按同一个编译证书读取。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

-- 赋值列的头部允许取界自身，尾部只取严格较小的值。两个根集核验 Σ₁ 语法。
variable (k : M.Models KP) in
set_predicate Ra_fq_matrix_d / ra_fq_matrix_m (P ι D j u N F r v:30) in M using k, k.1 :=
  ⟪KP.succ0_sat_l(v[27],v[1]) ∧ ι ∈ v[2] ∧ fn0_sat_l(v[2],v[27],v[3]) ∧ P ⊆ v[1] ∧
    (∀ i ∈ v[2], i ∉ D → ∀ x ∈ v[27], rd_entry0_sat_l(i,x,v[3]) → x ∈ v[1]) ∧
    (∀ x ∈ v[1], x ∈ P ↔ ∃ i ∈ v[2], i ∉ D ∧ rd_entry0_sat_l(i,x,v[3])) ∧
    Formula.satisfies_isTransitive_iff(v[10]) ∧ v[5] ∈ v[10] ∧ Res0_d(F,v[5],N,v[10]) ∧
    Sg_query0_d(v[10],D,v[9],v[2],v[4],v[5],v[7],v[8],j,u,ι,r,v[6]) ∧
    Ra_ix_d(v[15],v[16],v[17],v[18],v[19],v[20],v[21],v[22],v[23],v[24],v[11],v[4],v[5],v[6],v[25],v[26],v[12],ι,v[13]) ∧
    kpair0_sat_l(v[14],v[13],v[3]) ∧ kpair0_sat_l(v[0],v[1],v[14]) ∧
    KP.ord0_native_sat_l(v[1]) ∧ KP.n0_sat_l(v[2]) ∧ Ss1_roots0_d(v[10],v[5],v[4],v[28],v[29]) ∧ v[6] ∈ v[29]⟫

theorem ra_fq_matrix_delta_l {d} (P ι D j u N F r : Term d) (v : Fin 30 → Term d) :
    (ra_fq_matrix_m P ι D j u N F r v).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (.mem ..) <| .conj (fn0_delta_l ..) <| .conj (.atom ..) <| .conj
    (.forallMem _ (.imp (.neg (.mem ..)) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))) <| .conj
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (.conj (.neg (.mem ..)) (rd_entry0_delta_l ..))))) <|
    .conj (Formula.isTransitive_delta0 _) <| .conj (.mem ..) <| .conj (res0_delta_l ..) <|
    .conj (sg_query0_delta_l ..) <| .conj (ra_ix_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (KP.ord0_delta_l _) (.conj (KP.n0_delta_l _) (.conj (ss1_roots0_delta_l ..) (.mem ..)))

structure Ra_fq_params_d (k : M.Models KP) (ω : M.Domain) (v : Fin 7 → M.Domain) : Prop where
  length : M.mem (v 0) ω
  next : M.SuccessorOf (v 1) (v 0)
  input : M.mem (v 2) (v 0)
  defaultSlot : M.mem (v 3) (v 0)
  program : Sfm_d (kp_pair_l k) ω (v 4) (v 5)
  root : ∃ T, Sb_roots_d (kp_pair_l k) (v 5) (v 4) T ∧ M.mem (v 6) T

private def pr_fq_slots_l {d} (i : Fin 30) : Term (d+30) := .bound ⟨i.val,by omega⟩

private noncomputable def pr_fq_core_m : Formula 1 38 :=
  ra_fq_matrix_m (.bound 30) (.bound 31) (.bound 32) (.bound 33) (.bound 34) (.bound 35) (.bound 36) (.bound 37) pr_fq_slots_l

private def pr_fq_sign_m {d} (o : Bool) (f : Formula 1 d) : Formula 1 d := if o then f else .neg f

def Ra_fq_sign_d (o : Bool) (t : Prop) : Prop := if o then t else ¬ t

theorem ra_fq_sign_congr_l (o : Bool) {P Q : Prop} (h : P ↔ Q) : Ra_fq_sign_d o P ↔ Ra_fq_sign_d o Q := by
  cases o
  · exact not_congr h
  · exact h

private theorem pr_fq_sign_sat_l {d} (η : Env M d) (o : Bool) (f : Formula 1 d) :
    Formula.satisfies η (pr_fq_sign_m o f) ↔ (if o then Formula.satisfies η f else ¬ Formula.satisfies η f) := by
  cases o
  · exact Formula.satisfies_neg_iff ..
  · exact Iff.rfl

/-- 依次读取有限低序数集、固定槽位及固定矩阵的程序和根。 -/
noncomputable def pr_fq_m (o : Bool) : Formula 1 8 := rt_exists_m 30
  (.conj (pr_fq_sign_m o (.mem .newest .newest)) (pr_base_m pr_fq_core_m))

theorem pr_fq_sigma1_l (o : Bool) : Pr_sigma1_d (pr_fq_m o) := by
  have h : pr_fq_core_m.IsDelta0 := ra_fq_matrix_delta_l ..
  have a : Pr_delta_d (pr_fq_sign_m o (.mem (.newest : Term 38) .newest)) := by
    cases o
    · exact .neg (.predicate _)
    · exact .predicate _
  exact ((Pr_sigma1_d.bounded (.conj a (.pure h))).rt_exists_l (n := 30))

private theorem pr_fq_sign_closed_l {d} (o : Bool) (f : Formula 1 d) (h : f.FreeClosed) : (pr_fq_sign_m o f).FreeClosed := by
  cases o <;> exact h

theorem pr_fq_closed_l (o : Bool) : (pr_fq_m o).FreeClosed := by
  refine (rt_exists_closed_l _).mpr ⟨pr_fq_sign_closed_l o _ ⟨rfl,rfl⟩,pr_base_closed_l _ ?_⟩
  balance [ra_fq_matrix_m_freeClosed, Eq.refl]

private theorem pr_fq_read_l (k : M.Models KP) {B Q d R : M.Domain} (hs : Spred_d (kp_pair_l k) d B Q R)
    (tr : M.TransitiveSet B) (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 8) (o : Bool) :
    Formula.satisfies η (pr_fq_m o) ↔ ∃ v : Fin 30 → {x // M.mem x B}, (if o then M.mem (v 0).val Q else ¬ M.mem (v 0).val Q) ∧
      Ra_fq_matrix_d k (η.bound 0).val (η.bound 1).val (η.bound 2).val (η.bound 3).val (η.bound 4).val
        (η.bound 5).val (η.bound 6).val (η.bound 7).val (fun i => (v i).val) := by
  have h : pr_fq_core_m.IsDelta0 := ra_fq_matrix_delta_l ..
  rw [pr_fq_m, rt_exists_sat_l]
  apply exists_congr
  intro v
  have mark : Formula.satisfies (rt_push_d η 30 v) (.mem .newest .newest) ↔ M.mem (v 0).val Q :=
    (Formula.satisfies_mem_iff ..).trans (spred_read_l _ k hs (v 0).val (v 0).val).1
  rw [Formula.satisfies_conj_iff, pr_fq_sign_sat_l, mark, pr_base_sat_l _ k hs tr _ _ h]
  simp only [pr_fq_core_m, ra_fq_matrix_sat_l k, pr_eval_l]
  have eq (i : Fin 30) : (pr_fq_slots_l i).eval (rt_push_d η 30 v) = v i := rt_push_new_l η v i
  simp only [eq]
  try rfl

/-- 把归约中的查询写成地模型里的有界式，以便从主码实际分离关系图。 -/
def Ra_fq_rel_d (k : M.Models KP) (o : Bool) (B Q S : M.Domain) (v : Fin 7 → M.Domain) : Prop :=
  ∃ w : Fin 30 → M.Domain, (∀ j, M.mem (w j) B) ∧ (if o then M.mem (w 0) Q else ¬ M.mem (w 0) Q) ∧
    Ra_fq_matrix_d k S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) w

noncomputable def ra_fq_rel_m {d} (o : Bool) (B Q S : Term d) (v : Fin 7 → Term d) : Formula 1 d :=
  rt_bexists_m 30 B (.conj (pr_fq_sign_m o (.mem .newest (rt_lift_m 30 Q)))
    (ra_fq_matrix_m (rt_lift_m 30 S) (rt_lift_m 30 (v 0)) (rt_lift_m 30 (v 1)) (rt_lift_m 30 (v 2))
      (rt_lift_m 30 (v 3)) (rt_lift_m 30 (v 4)) (rt_lift_m 30 (v 5)) (rt_lift_m 30 (v 6)) pr_fq_slots_l))

theorem ra_fq_rel_delta_l {d} (o : Bool) (B Q S : Term d) (v : Fin 7 → Term d) : (ra_fq_rel_m o B Q S v).IsDelta0 := by
  apply rt_bexists_delta_l
  refine .conj ?_ (ra_fq_matrix_delta_l ..)
  cases o
  · exact .neg (.mem ..)
  · exact .mem ..

@[simp] theorem ra_fq_rel_m_freeClosed {d} (o : Bool) (B Q S : Term d) (v : Fin 7 → Term d)
    (hB : B.freeSupport = []) (hQ : Q.freeSupport = []) (hS : S.freeSupport = [])
    (hv : ∀ j, (v j).freeSupport = []) : (ra_fq_rel_m o B Q S v).FreeClosed := by
  apply rt_bexists_closed_l _ _ hB
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 30 t).freeSupport = [] := by
    simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using h
  exact ⟨pr_fq_sign_closed_l o _ ⟨rfl,lift Q hQ⟩,ra_fq_matrix_m_freeClosed _ _ _ _ _ _ _ _ _ (lift S hS)
    (lift _ (hv 0)) (lift _ (hv 1)) (lift _ (hv 2)) (lift _ (hv 3)) (lift _ (hv 4)) (lift _ (hv 5)) (lift _ (hv 6)) (fun _ => rfl)⟩

theorem ra_fq_rel_sat_l (k : M.Models KP) (o : Bool) {d} (η : Env M d) (B Q S : Term d) (v : Fin 7 → Term d) :
    Formula.satisfies η (ra_fq_rel_m o B Q S v) ↔ Ra_fq_rel_d k o (B.eval η) (Q.eval η) (S.eval η) (fun j => (v j).eval η) := by
  rw [ra_fq_rel_m,rt_bexists_sat_l]
  apply exists_congr
  intro w
  simp only [Formula.satisfies_conj_iff,pr_fq_sign_sat_l,Formula.satisfies_mem_iff,ra_fq_matrix_sat_l k,rt_lift_eval_l]
  have eq (i : Fin 30) : (pr_fq_slots_l i).eval (rt_push_d η 30 w) = w i := rt_push_new_l η w i
  simp only [eq]
  rfl

set_predicate_rule fq_rel := ra_fq_rel_sat_l

theorem ra_fq_rel_read_l (k : M.Models KP) {B Q d R P : M.Domain} (hs : Spred_d (kp_pair_l k) d B Q R)
    (tr : M.TransitiveSet B) (pB : M.mem P B) (v : Fin 7 → {x // M.mem x B}) (o : Bool) :
    Ra_fq_rel_d k o B Q P (fun j => (v j).val) ↔ Formula.satisfies
      (⟨Fin.cases ⟨P,pB⟩ v,fun _ => ⟨P,pB⟩⟩ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 8) (pr_fq_m o) := by
  refine Iff.trans ?_ (pr_fq_read_l k hs tr _ o).symm
  exact ⟨fun ⟨w,hw,h⟩ => ⟨fun i => ⟨w i,hw i⟩,h⟩,fun ⟨w,h⟩ => ⟨fun i => (w i).val,fun i => (w i).property,h⟩⟩

private theorem pr_template_read_l (Z : M.Models ZF) {ω K D n s N F r m G q V W c C A R b : M.Domain}
    (hw : M.IsOmega ω) {d : Nat} {φ : Formula 1 (2+d)} (v : Fin (2+d) → M.Domain)
    (hv : ∀ i, Num_d i.val (v i)) (kD : Num_d (2+d) K) (succ : M.SuccessorOf D K) (kn : M.mem K n)
    (nw : M.mem n ω) (hF : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω N F) (rn : M.mem r N)
    (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω s m G q)
    (g : Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω N F m G q)
    (cert : Sg_query_d (kp_pair_l (ZF.modelsKP Z)) D n m G V W (v ⟨d, by omega⟩) (v ⟨d+1, by omega⟩) K r q)
    (comp : Pr_compile_d (kp_pair_l (ZF.modelsKP Z)) ω N F r v φ)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet C)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2)
    {S : M.Domain} (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S n C) (bC : M.mem b C)
    (bound : M.MemberSubset (η.bound 0).val b)
    (tail : ∀ x, M.mem x (η.bound 0).val ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ Rd_entry_d i x S) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C (η.bound 1).val s K S b ↔ Formula.satisfies η (rt_exists_m d φ) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  let P := η.bound 0
  let p := η.bound 1
  let j : Fin (2+d) := ⟨d,by omega⟩
  let u : Fin (2+d) := ⟨d+1,by omega⟩
  have kw := num_mem_l Z.1 hw kD
  have jk := num_lt_l Z.1 (hv j) kD j.isLt
  have uk := num_lt_l Z.1 (hv u) kD u.isLt
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z fn p.property (ω := ω)
  obtain_dep ⟨h, upd, hh⟩ := senv_update_exists_l I Z ff kw bC
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω C
  have nk : n ≠ K := fun eq => KP.mem_irrefl_d k n (eq.symm ▸ kn)
  have np := (upd.2 n p.val).mpr (.inr ⟨nk, (fill.2 n p.val).mpr ⟨nw, .inr ⟨KP.mem_irrefl_d k n,rfl⟩⟩⟩)
  have kb := (upd.2 K b).mpr (.inl ⟨rfl,rfl⟩)
  have spec x : M.mem x P.val ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x h := by
    refine (tail x).trans (exists_congr fun i => and_congr_right fun in' => and_congr_right fun iD => ?_)
    have ne : i ≠ K := fun eq => iD (eq.symm ▸ succ.predecessor_mem)
    exact ((fill.2 i x).trans ⟨fun h => h.2.elim And.right (fun h => (h.1 in').elim),
        fun h => ⟨ow.transitive n nw i in', .inl ⟨in',h⟩⟩⟩).symm.trans
      ⟨fun h => (upd.2 i x).mpr (.inr ⟨ne,h⟩), fun h => ((upd.2 i x).mp h).elim (fun h => (ne h.1).elim) And.right⟩
  rw [ssk_wit_decode_l I Z.1 nw fn fill upd, satisfies_decode_l I Z.1 hs.1 form hE,
    cert.read_l I Z hw nw kw kn jk uk succ g.program hs tr hE ((hE h).mpr hh) np kb bound spec, rt_exists_sat_l]
  have val (w : Fin d → {x // M.mem x C}) (f : M.Domain) (fe : M.mem f E)
      (args : ∀ i, M.PairMember I (v i) ((rt_push_d η d w).bound i).val f) :
      Ssat_d I C R E G m r f ↔ Formula.satisfies (rt_push_d η d w) φ :=
    (g.sat_l I Z hF rn C R E f).symm.trans (comp hs tr hE fe _ args)
  have slots (w : Fin d → {x // M.mem x C}) :
      (rt_push_d η d w).bound j = P ∧ (rt_push_d η d w).bound u = p :=
    ⟨rt_push_old_l η w 0, rt_push_old_l η w 1⟩
  constructor
  · rintro ⟨f,fe,_,jf,uf,hr⟩
    have exists_val (i : Fin d) : ∃ y : {x // M.mem x C}, M.PairMember I (v ⟨i.val, by omega⟩) y.val f := by
      obtain_dep ⟨y,yC,iy⟩ := ((hE f).mp fe).2.2 _ (num_mem_l Z.1 hw (hv ⟨i.val,by omega⟩))
      exact ⟨⟨y,yC⟩,iy⟩
    let w (i : Fin d) := Classical.choose (exists_val i)
    have args i : M.PairMember I (v i) ((rt_push_d η d w).bound i).val f := by
      by_cases hi : i.val < d
      · let o : Fin d := ⟨i.val,hi⟩
        have ei : i = ⟨o.val,by omega⟩ := Fin.ext rfl
        rw [ei,rt_push_new_l η w o]
        exact Classical.choose_spec (exists_val o)
      · rcases (show i = j ∨ i = u from by
          have h := i.isLt
          have eq : i.val = d ∨ i.val = d+1 := by omega
          exact eq.imp Fin.ext Fin.ext) with rfl | rfl
        · rw [(slots w).1]
          exact jf
        · rw [(slots w).2]
          exact uf
    exact ⟨w,(val w f fe args).mp hr⟩
  · rintro ⟨w,hwφ⟩
    let ξ := rt_push_d η d w
    obtain_dep ⟨l,a,nl,fa,read⟩ := ra_s1_assign_l Z hw v (fun i => (ξ.bound i).val) hv (fun i => (ξ.bound i).property)
    have eq := num_unique_l Z.1 nl kD
    subst l
    obtain_dep ⟨e,extend,fe⟩ := senv_fill_exists_l I Z fa p.property (ω := ω)
    obtain_dep ⟨f,ff,in',out⟩ := senv_patch_l I Z hh fe (ow.transitive K kw)
    have args i : M.PairMember I (v i) (ξ.bound i).val f := by
      have rv := num_mem_l Z.1 hw (hv i)
      have rk := num_lt_l Z.1 (hv i) kD i.isLt
      exact (in' _ _ rk).mp ((extend.2 _ _).mpr ⟨rv,.inl ⟨rk,read i⟩⟩)
    refine ⟨f,(hE f).mpr ff,out,?_,?_,(val w f ((hE f).mpr ff) args).mpr hwφ⟩
    · have hj := args j
      change M.PairMember I (v j) ((rt_push_d η d w).bound j).val f at hj
      rw [(slots w).1] at hj
      exact hj
    · have hu := args u
      change M.PairMember I (v u) ((rt_push_d η d w).bound u).val f at hu
      rw [(slots w).2] at hu
      exact hu

private theorem ra_program_scope_l {k : M.Models KP} {ω m F U : M.Domain} (f : Sfm_d (kp_pair_l k) ω m F)
    (tr : M.TransitiveSet U) (fU : M.mem F U) : Fn0_d m U F :=
  fn0_of_function_l k ⟨f.2.1.2.1,f.2.1.2.2,fun i hi =>
    ((f.2.1.2.2 i).mp hi).imp fun _ h => ⟨(rd_entry_transitive_l tr fU h).2,h⟩⟩

/-- 固定程序后，查询行及有界证书在任一相应的低层存在。此构造不使用主码谓词。 -/
theorem ja_fq_matrix_l (Z : M.Models ZF) {ω A β B ρ P ι D j u N F r T : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hB : Ja_value_d A β B)
    (lim : M.IsLimitOrdinal ρ) (nat : M.MemberSubset ω B) (low : M.MemberSubset ρ B)
    (iD : M.SuccessorOf D ι) (iw : M.mem ι ω) (ji : M.mem j ι) (ui : M.mem u ι)
    (hF : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω N F) (hT : Sb_roots_d (kp_pair_l (ZF.modelsKP Z)) F N T) (rT : M.mem r T)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (small : M.MemberSubset P ρ) :
    ∃ w : Fin 30 → {x // M.mem x B}, Ra_fq_matrix_d (ZF.modelsKP Z) P ι D j u N F r (fun l => (w l).val) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hB
  have cl := (ja_value_closed_l K ob hB).1
  obtain_dep ⟨D',d',Dw⟩ := hw.1.2 ι iw
  have de := Structure.SuccessorOf.eq Z.1 d' iD
  subst D'
  have un : M.IsUnionOf ρ ρ := fun x => ⟨lim.2.2 x,fun ⟨y,yr,xy⟩ => lim.1.transitive y yr x xy⟩
  obtain_dep ⟨b,br,bound⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 fin small
  obtain_dep ⟨m,mw,le⟩ := fin
  obtain_dep ⟨n₀,s₀,n₀w,_,onto⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  obtain_dep ⟨sD,fD,const⟩ := ZF.exists_constantFunction Z I (source := D) br
  obtain_dep ⟨n,s,nw,add,fn,head,rest⟩ := ZF.fseq_join_l I Z hw Dw n₀w fD (onto.1.1.mono_target_l I small)
  have Dn y (hy : M.mem y D) := (ZF.ordinalAddition_mem_iff Z I (ow.mem n₀w) add).mpr (.inl hy)
  have inn := Dn ι iD.predecessor_mem
  have read x : M.mem x P ↔ ∃ j, M.mem j n ∧ ¬ M.mem j D ∧ Rd_entry_d j x s := by
    constructor
    · intro px
      obtain_dep ⟨j,jn,jx⟩ := onto.2 x px
      obtain_dep ⟨_,h,add',hx⟩ := (rest.2 j x).mp jx
      exact ⟨h,fn.input_mem_of_pairMember hx,fun hD => KP.mem_irrefl_d k h
        (ZF.ordinalAddition_left_member_mem_value Z I (ow.mem Dw) ((ow.mem n₀w).mem jn) hD add'),hx⟩
    · rintro ⟨i,in',iD,ix⟩
      obtain_dep ⟨j,jn,add'⟩ := ((ZF.ordinalAddition_mem_iff Z I (ow.mem n₀w) add).mp in').resolve_left iD
      exact onto.1.1.output_mem_of_pairMember ((rest.2 j x).mpr ⟨jn,i,add',ix⟩)
  obtain_dep ⟨m,G,T',W',q,V,W,g,hU,qU,cert⟩ := sg_query_build_l I Z (D := D) hw nw iw inn ji ui hF hT rT
  obtain_dep ⟨a,ga⟩ := I.total G q
  have form : Sformula_d I ω a m G q := ⟨ga,g.program,g.root⟩
  have aB := rd_sformula_mem_l Z hw cl nat form
  have GB := (ga.mem_l M tr aB).1
  obtain_dep ⟨U,uB,trans,gU⟩ := ja_transitive_enclosure_l Z hB GB
  have data := cert
  obtain_dep ⟨t,_,_,_,_,nt,btest,_,_,_,bind⟩ := data
  have sw {j k} (jw : M.mem j ω) (h : M.SuccessorOf k j) : M.mem k ω := by
    obtain_dep ⟨k',h',kw⟩ := hw.1.2 j jw
    exact Structure.SuccessorOf.eq Z.1 h' h ▸ kw
  have vB : M.mem V B := by
    obtain_dep ⟨_,_,_,_,_,_,⟨l,nl,fv,_⟩,_⟩ := btest
    exact rd_finite_seq_mem_l Z hw cl aB (sw nw nl) (fv.mono_target_l I fun y ym => nat y (ow.transitive m g.program.1 y ym))
  have wB : M.mem W B := by
    obtain_dep ⟨l,il,fw,_⟩ := bind
    exact rd_finite_seq_mem_l Z hw cl aB (sw iw il) (fw.mono_target_l I fun y ym => nat y (ow.transitive m g.program.1 y ym))
  obtain_dep ⟨U',b',X,η',P',t',Y,θ,Q',H,J,c',z,i,uB',bB',xB,hη,pB',tB',yB,θB,qB',hB',jB,cB,zB,iB,number⟩ :=
    ja_ix_exists_l Z hw ob hB nat iw form
  have bB := low b br
  have sB := rd_finite_seq_mem_l Z hw cl bB nw (fn.mono_target_l I low)
  obtain_dep ⟨w,key⟩ := I.total i s
  obtain_dep ⟨e,tag⟩ := I.total b w
  have wB' := cl .opair i s i iB sB iB w (rd_opair_value_l Z.1 key)
  have eB := cl .opair b w b bB wB' bB e (rd_opair_value_l Z.1 tag)
  have finite {T} (ht : M.MemberSubset T m) := ZF.finite_subset_l I Z
    ⟨m,g.program.1,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ ht
  have lowT {T} (ht : M.MemberSubset T m) := rd_finite_mem_l Z hw cl aB (finite ht)
    (fun y hy => nat y (ow.transitive m g.program.1 y (ht y hy)))
  have qB := nat q (ow.transitive m g.program.1 q g.root)
  have head' j (hj : M.mem j D) := ((head.2 j b).mp ((const j b).mpr ⟨hj,rfl⟩)).2
  obtain_dep ⟨d,bd⟩ := KP.exists_successor k b
  have dB' := rd_succ_closed_l k cl bB bd
  have fd := (fn0_of_function_l k fn).retarget_l (C := d) (by
    intro i x ix
    by_cases iD : M.mem i D
    · have eq := fn.1.2 i x b ix (head' i iD)
      exact eq.symm ▸ bd.predecessor_mem
    · have xb := bound x ((read x).mpr ⟨i,fn.input_mem_of_pairMember ix,iD,ix⟩)
      exact (bd x).mpr (.inl xb))
  let a₀ : Fin 30 → {x // M.mem x B} := fun j => [⟨e,eB⟩,⟨b,bB⟩,⟨n,nat n nw⟩,⟨s,sB⟩,⟨m,nat m form.2.1.1⟩,
    ⟨G,GB⟩,⟨q,qB⟩,⟨V,vB⟩,⟨W,wB⟩,⟨t,nat t (sw nw nt)⟩,⟨U,uB⟩,⟨a,aB⟩,⟨z,zB⟩,⟨i,iB⟩,⟨w,wB'⟩,
    ⟨U',uB'⟩,⟨b',bB'⟩,⟨X,xB⟩,⟨η',hη⟩,⟨P',pB'⟩,⟨t',tB'⟩,⟨Y,yB⟩,⟨θ,θB⟩,⟨Q',qB'⟩,⟨H,hB'⟩,⟨J,jB⟩,⟨c',cB⟩,⟨d,dB'⟩,⟨T',lowT hU.1.1⟩,⟨W',lowT hU.2.1⟩].get j
  obtain_dep ⟨ω',hw',ng⟩ := KPi.exists_omega_l K
  have nn := (ng n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw)
  exact ⟨a₀,bd,inn,fd,bound,fun i in' iD x _ ix => bound x ((read x).mpr ⟨i,in',iD,ix⟩),
    fun x _ => read x,trans,gU,res0_of_restriction_l k (ra_program_scope_l form.2.1 trans gU) g.cut,
    (sg_query0_read_l trans gU nt iD).mpr cert,number,key,tag,(KP.ord0_iff_l k).mpr (lim.1.mem br),nn,
    (ss1_roots0_read_l trans gU).mpr hU,qU⟩

/-- 固定矩阵只编译一次。低层有实际查询行，且任何通过核验的行都读取同一真值。 -/
theorem Ra_r1_d.fixed_query_l (Z : M.Models ZF) {ω A α c C ρ p β B Q d R A' S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S) (pc : M.mem p C)
    {l : Nat} {φ : Formula 1 (2+l)} (hp : Pr_delta_d φ) (cp : φ.FreeClosed) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ v : Fin 7 → {x // M.mem x B}, Ra_fq_params_d k ω (fun j => (v j).val) ∧
      ∀ {P}, (pB : M.mem P B) → Finite_d I ω P → M.MemberSubset P ρ →
      let valid (w : Fin 30 → {x // M.mem x B}) := Ra_fq_matrix_d k P (v 0).val (v 1).val (v 2).val
        (v 3).val (v 4).val (v 5).val (v 6).val (fun i => (w i).val)
      (∃ w, valid w) ∧ ∀ w, valid w → (M.mem (w 0).val Q ↔ Formula.satisfies
        (⟨Fin.cases ⟨P,h.initial P pB⟩ (fun _ => ⟨p,pc⟩),fun _ => ⟨p,pc⟩⟩ :
          Env (smdl_structure_l I (R := S) hs.1.2.1) 2) (rt_exists_m l φ)) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  let tr := ja_value_trans_l K hC
  let tB := ja_value_trans_l K h.level
  let cl := (ja_value_closed_l K h.index.1 h.level).1
  have ρB : M.MemberSubset ρ B := fun y hy => ((h.height y).mp hy).1
  have ρC : M.MemberSubset ρ C := fun y hy => h.initial y (ρB y hy)
  have nat : M.MemberSubset ω B := fun y hy => ρB y (ja_pr1_omega_l Z hw oa hC hρ y hy)
  obtain_dep ⟨N,F,r,T,v,hF,hT,rT,hv,comp⟩ := pr_delta_code_l I Z hw hp cp
  obtain_dep ⟨ι,kD⟩ := num_exists_l k (2+l)
  have iw := num_mem_l Z.1 hw kD
  obtain_dep ⟨D,iD,Dw⟩ := hw.1.2 ι iw
  let j : Fin (2+l) := ⟨l,by omega⟩
  let u : Fin (2+l) := ⟨l+1,by omega⟩
  have ji := num_lt_l Z.1 (hv j) kD j.isLt
  have ui := num_lt_l Z.1 (hv u) kD u.isLt
  obtain_dep ⟨f,tag⟩ := I.total F r
  have fB := rd_sformula_mem_l Z hw cl nat (show Sformula_d I ω f N F r from ⟨tag,hF,hT.1 _ rT⟩)
  have low := tag.mem_l M tB fB
  let v₀ : Fin 7 → {x // M.mem x B} := fun i =>
    [⟨ι,nat ι iw⟩,⟨D,nat D Dw⟩,⟨v j,nat _ (ow.transitive ι iw _ ji)⟩,⟨v u,nat _ (ow.transitive ι iw _ ui)⟩,
      ⟨N,nat N hF.1⟩,⟨F,low.1⟩,⟨r,low.2⟩].get i
  have lim := ja_pr1_limit_l Z hw oa hC ρC hρ
  refine ⟨v₀,⟨iw,iD,ji,ui,hF,T,hT,rT⟩,
    fun {P} pB fin small => ⟨ja_fq_matrix_l Z hw h.index.1 h.level lim nat ρB iD iw ji ui hF hT rT fin small,?_⟩⟩
  let η : Env (smdl_structure_l I (R := S) hs.1.2.1) 2 :=
    ⟨Fin.cases ⟨P,h.initial P pB⟩ (fun _ => ⟨p,pc⟩),fun _ => ⟨p,pc⟩⟩
  obtain_dep ⟨ω',hw',ng⟩ := KPi.exists_omega_l K
  intro w mat
  obtain_dep ⟨bs,ιn,fn,subP,small',tail,tu,gU,restrict,cert,num,key,tag,ob,nn,roots,qr⟩ := mat
  obtain ⟨form,hz,iw,idx⟩ := num.read_l Z hw
  have br := (h.height (w 1).val).mpr ⟨(w 1).property,(KP.ord0_iff_l k).mp ob⟩
  have nw := hw'.eq_l Z.1 hw ▸ (ng _).mpr nn
  have fr := (fn0_function_l k fn).mono_target_l I (fun x hx => ((bs x).mp hx).elim
    (lim.1.transitive _ br x) (fun e => (Z.1.eq_of_same_members _ _ e).symm ▸ br))
  have ha : Ss1_formula_d I ω (w 11).val (w 4).val (w 5).val (w 6).val :=
    ⟨form,(w 28).val,(w 29).val,(ss1_roots0_read_l tu gU).mp roots,qr⟩
  have diag := (h.query_l Z hw br key tag nw fr iw idx hz ha).2
  have tail' x : M.mem x P ↔ ∃ i, M.mem i (w 2).val ∧ ¬ M.mem i D ∧ Rd_entry_d i x (w 3).val := by
    exact ⟨fun h => (tail x (subP x h)).mp h,fun ⟨i,in',iD,ix⟩ =>
      (tail x (small' i in' iD x (fn.bound_l ix).2 ix)).mpr ⟨i,in',iD,ix⟩⟩
  have cut := res0_restriction_l k (ra_program_scope_l form.2.1 tu gU) restrict
  have g : Sbuild_d I ω N (F : M.Domain) (w 4).val (w 5).val (w 6).val :=
    ⟨form.2.1,cut,sfm_prefix_subset_l I hF form.2.1 cut,form.2.2⟩
  have code := (sg_query0_read_l tu gU cert.1 iD).mp cert
  exact ((spred_read_l I k h.model (w 0).val (w 0).val).1.symm.trans diag).trans
    (pr_template_read_l Z hw v hv kD iD ιn nw hF (hT.1 r rT) form g code comp hs tr η (fr.mono_target_l I ρC) (ρC _ br) subP tail')

/-- 任意固定有界矩阵的有限序数参数查询，由第一归约中的同一个 Σ₁ 公式读取。 -/
theorem Ra_r1_d.fixed_formula_l (Z : M.Models ZF) {ω A α c C ρ p β B Q d R A' S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S) (pc : M.mem p C)
    {l : Nat} {φ : Formula 1 (2+l)} (hp : Pr_delta_d φ) (cp : φ.FreeClosed) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ v : Fin 7 → {x // M.mem x B}, Ra_fq_params_d k ω (fun j => (v j).val) ∧
      ∀ {P}, (pB : M.mem P B) → Finite_d I ω P → M.MemberSubset P ρ → ∀ o : Bool,
      (Formula.satisfies (⟨Fin.cases ⟨P,pB⟩ v,fun _ => ⟨P,pB⟩⟩ :
        Env (smdl_structure_l I (R := R) h.model.1.2.1) 8) (pr_fq_m o) ↔
      let t := Formula.satisfies (⟨Fin.cases ⟨P,h.initial P pB⟩ (fun _ => ⟨p,pc⟩),fun _ => ⟨p,pc⟩⟩ :
        Env (smdl_structure_l I (R := S) hs.1.2.1) 2) (rt_exists_m l φ)
      Ra_fq_sign_d o t) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) h.level
  obtain_dep ⟨v,params,read⟩ := h.fixed_query_l Z hw oa hC hρ hs pc hp cp
  refine ⟨v,params,fun {P} pB fin small o => ?_⟩
  let ξ : Env (smdl_structure_l I (R := R) h.model.1.2.1) 8 := ⟨Fin.cases ⟨P,pB⟩ v,fun _ => ⟨P,pB⟩⟩
  obtain_dep ⟨⟨w,mat⟩,truth⟩ := read pB fin small
  refine (pr_fq_read_l k h.model tr ξ o).trans ⟨?_,?_⟩
  · rintro ⟨a,mark,cert⟩
    exact (ra_fq_sign_congr_l o (truth a cert)).mp mark
  · intro ht
    exact ⟨w,(ra_fq_sign_congr_l o (truth w mat)).mpr ht,mat⟩

end YesMetaZFC.SetTheory.InnerModel
