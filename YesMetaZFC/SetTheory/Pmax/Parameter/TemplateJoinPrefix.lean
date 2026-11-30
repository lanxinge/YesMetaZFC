import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePacking
import YesMetaZFC.SetTheory.Descriptive.Coding.PrefixMap
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite

/-! # 配对实数到原参数载荷的实际同长前缀图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 输入的第一列是原尾列载荷，第二列是待加入的实数。按输出坐标读取相应的一个输入字母。 -/
set_predicate Kq_join_bit_d / kq_join_bit_m (ω L J N o r k) in M using (Extensional M) :=
  ⟪∃ i ∈ ω, ∃ l ∈ ω, Kq_pair_d(L,J,i,l,k) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(i,o) ∧
      ∃ j ∈ ω, ∃ y ∈ ω, ∃ a ∈ ω, ∃ d ∈ ω,
        Kq_pair_d(L,J,j,y,l) ∧ Kq_pair_d(L,N,a,y,d) ∧ rd_entry0_sat_l(j,d,r)) ∨
    ∃ p ∈ ω, ∃ m ∈ ω, ∃ s ∈ ω, ∃ c ∈ ω, ∃ d ∈ ω,
      KP.succ0_sat_l(i,p) ∧ Kq_pair_d(L,J,p,l,m) ∧ KP.succ0_sat_l(s,m) ∧
        Kq_pair_d(L,N,s,c,d) ∧ rd_entry0_sat_l(m,d,r))⟫

theorem kq_join_bit_delta_l {n} (ω L J N o r k : Term n) : (kq_join_bit_m ω L J N o r k).IsDelta0 := by
  refine .existsMem _ <| .existsMem _ <| .conj (kq_pair_delta_l ..) <| .disj ?_ ?_
  · refine .conj (.atom ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ ?_
    exact .conj (kq_pair_delta_l ..) (.conj (kq_pair_delta_l ..) (rd_entry0_delta_l ..))
  · refine .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ ?_
    exact .conj (KP.succ0_delta_l ..) (.conj (kq_pair_delta_l ..) (.conj (KP.succ0_delta_l ..)
      (.conj (kq_pair_delta_l ..) (rd_entry0_delta_l ..))))

set_predicate Kq_join_prefix_d / kq_join_prefix_m (ω L J N o n u v) in M using (Extensional M) :=
  ⟪Fn0_d(n,ω,u) ∧ Fn0_d(n,ω,v) ∧ ∀ k ∈ n, ∀ d ∈ ω,
    rd_entry0_sat_l(k,d,v) ↔ (KP.succ0_sat_l(d,k) ∧ Kq_join_bit_d(ω,L,J,N,o,u,k)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(d,o) ∧ ¬ Kq_join_bit_d(ω,L,J,N,o,u,k))⟫

theorem kq_join_prefix_delta_l {n} (ω L J N o d u v : Term n) :
    (kq_join_prefix_m ω L J N o d u v).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.disj (.conj (KP.succ0_delta_l ..) (kq_join_bit_delta_l ..))
      (.conj (.atom ..) (.neg (kq_join_bit_delta_l ..))))))))

variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 位检验只查看输出位置以前或同位置的输入。旧尾列的坐标严格早于插入后的坐标。 -/
theorem kq_join_bit_restrict_l {ω L J N o n u r k : M.Domain}
    (hw : M.IsOmega ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (nw : M.mem n ω) (kn : M.mem k n) (fu : Fn0_d n ω u)
    (fr : M.IsSetFunction I r) (ur : M.MemberSubset u r) :
    Kq_join_bit_d ω L J N o u k ↔ Kq_join_bit_d ω L J N o r k := by
  have ow := hw.isOrdinal K
  have cut := (ds_restrict_iff_l I (fn0_function_l K fu) fr).mpr ur
  have reach {i l j y : M.Domain} (il : Kq_pair_d L J i l k) (jy : Kq_pair_d L J j y l) : M.mem j n := by
    obtain ⟨iw,lw,il⟩ := (table i l k).mp il
    obtain ⟨jw,yw,jy⟩ := (table j y l).mp jy
    have bound j' (hj : M.mem j' j) := oc_pair_right_bound_l I Z hw iw lw il j'
      (oc_pair_left_bound_l I Z hw jw yw jy j' hj)
    exact ordinal_down_l K (ow.mem jw) (ow.mem nw) bound kn
  have prior {i l p m : M.Domain} (il : Kq_pair_d L J i l k) (pm : Kq_pair_d L J p l m)
      (sp : M.SuccessorOf i p) : M.mem m n := by
    obtain ⟨iw,lw,il⟩ := (table i l k).mp il
    exact (ow.mem nw).transitive k kn m (oc_pair_first_lt_l I Z hw lw iw sp.predecessor_mem
      ((table p l m).mp pm).2.2 il)
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun l => and_congr_right fun _ =>
    and_congr_right fun il => or_congr ?_ ?_
  · exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => exists_congr fun d =>
      and_congr_right fun _ => and_congr_right fun jy => and_congr_right fun _ =>
      (cut.2 j d).trans (and_iff_right (reach il jy))
  · exact exists_congr fun p => and_congr_right fun _ => exists_congr fun m => and_congr_right fun _ =>
      exists_congr fun s => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      exists_congr fun d => and_congr_right fun _ => and_congr_right fun sp => and_congr_right fun pm =>
        and_congr_right fun _ => and_congr_right fun _ => (cut.2 m d).trans (and_iff_right (prior il pm sp))

include Z in
private theorem kq_join_word_l {ω L J N o n u : M.Domain}
    (hw : M.IsOmega ω) (ow : M.mem o ω) (nw : M.mem n ω) (fu : Fn0_d n ω u) :
    ∃ v, Kq_join_prefix_d ω L J N o n u v := by
  classical
  let ρ : Env M 6 := ⟨fun i => [ω,L,J,N,o,u].get i,fun _ => o⟩
  let bit : Formula 1 8 := kq_join_bit_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1)
  let φ : BinarySchema 6 := {
    code := closedₛ[by simp -implicitDefEqProofs [bit,Definitional.Formula.FreeClosed]] (.disj (.conj (KP.succ0_m .newest (.bound 1)) bit)
      (.conj (Formula.extensionalEq .newest (.bound 6)) (.neg bit))) }
  have sat k d : φ.denote ρ k d ↔ (M.SuccessorOf d k ∧ Kq_join_bit_d ω L J N o u k) ∨
      (d = o ∧ ¬ Kq_join_bit_d ω L J N o u k) := by
    simp only [φ,bit,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff,KP.succ0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1,kq_join_bit_sat_l Z.1]
    rfl
  have choose k (kn : M.mem k n) := hw.1.2 k ((hw.isOrdinal K).transitive n nw k kn)
  obtain ⟨v,fv,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := n) (target := ω)
    (fun k kn => by
      by_cases yes : Kq_join_bit_d ω L J N o u k
      · obtain ⟨d,step,_⟩ := choose k kn
        exact ⟨d,(sat k d).mpr (.inl ⟨step,yes⟩)⟩
      · exact ⟨o,(sat k o).mpr (.inr ⟨rfl,yes⟩)⟩)
    (fun k _ d e hd he => by
      rcases (sat k d).mp hd with ⟨sd,yes⟩ | ⟨rfl,no⟩ <;> rcases (sat k e).mp he with ⟨se,yes'⟩ | ⟨rfl,no'⟩
      · exact sd.eq Z.1 se
      · exact (no' yes).elim
      · exact (no yes').elim
      · rfl)
    (fun k d kn h => ((sat k d).mp h).elim
      (fun ⟨s,_⟩ => let ⟨e,se,ew⟩ := choose k kn; se.eq Z.1 s ▸ ew) (fun ⟨eq,_⟩ => eq.symm ▸ ow))
  exact ⟨v,fu,fn0_of_function_l K fv,fun k kn d _ => (read k d).trans ((and_iff_right kn).trans (sat k d))⟩

/-- 在所有实际有限词上一次构造完整重编图，证书使用有界公式读取。 -/
theorem kq_join_graph_l {ω L J N o F : M.Domain} (hw : M.IsOmega ω) (ow : M.mem o ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (space : Fseq_space_d I ω ω F) :
    ∃ g, Pf_map_d I ω F g ∧ ∀ u v n, Rd_entry_d u v g → M.mem n ω → Fn0_d n ω u →
      Kq_join_prefix_d ω L J N o n u v := by
  let ρ : Env M 5 := ⟨fun i => [ω,L,J,N,o].get i,fun _ => o⟩
  let φ : BinarySchema 5 := {code := closedₛ (Formula.existsMem (.bound 2)
    (kq_join_prefix_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 2) (.bound 1)))}
  have sat u v : φ.denote ρ u v ↔ ∃ n, M.mem n ω ∧ Kq_join_prefix_d ω L J N o n u v := by
    simp only [schema_read, φ]
    exact (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun n => and_congr_right fun _ =>
      kq_join_prefix_sat_l Z.1 ((ρ.push u).push v |>.push n) ..)
  obtain ⟨g,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun u uF => by
      obtain ⟨n,nw,fu⟩ := (space u).mp uF
      obtain ⟨v,cert⟩ := kq_join_word_l Z hw ow nw (fn0_of_function_l K fu)
      exact ⟨v,(sat u v).mpr ⟨n,nw,cert⟩⟩)
    (fun u _ v v' hv hv' => by
      obtain ⟨n,_,fu,fv,cv⟩ := (sat u v).mp hv
      obtain ⟨m,_,fu',fv',cv'⟩ := (sat u v').mp hv'
      have eq := (fn0_function_l K fu').2.1.eq Z.1 (fn0_function_l K fu).2.1
      subst m
      exact fv.ext_l Z.1 fv' fun k kn => by
        obtain ⟨d,dw,kd⟩ := fv.2.1 k kn
        exact ⟨d,kd,(cv' k kn d dw).mpr ((cv k kn d dw).mp kd)⟩)
    (fun u v _ hv => by
      obtain ⟨n,nw,_,fv,_⟩ := (sat u v).mp hv
      exact (space v).mpr ⟨n,nw,fn0_function_l K fv⟩)
  have read u v n (uv : Rd_entry_d u v g) (_ : M.mem n ω) (fu : Fn0_d n ω u) :
      Kq_join_prefix_d ω L J N o n u v := by
    obtain ⟨m,_,cert⟩ := (sat u v).mp ((graph u v).mp uv).2
    have eq := (fn0_function_l K cert.1).2.1.eq Z.1 (fn0_function_l K fu).2.1
    exact eq ▸ cert
  refine ⟨g,⟨fn,fun u v n uv nw fu => (read u v n uv nw fu).2.1,?_⟩,read⟩
  intro u v r s uv rs ur
  obtain ⟨n,nw,fu⟩ := (space u).mp (fn.input_mem_of_pairMember uv)
  obtain ⟨m,mw,fr⟩ := (space r).mp (fn.input_mem_of_pairMember rs)
  have cv := read u v n uv nw (fn0_of_function_l K fu)
  have cs := read r s m rs mw (fn0_of_function_l K fr)
  intro p hp
  obtain ⟨k,kn,d,dw,kp⟩ := cv.2.1.1 p hp
  obtain ⟨a,_,ka⟩ := fu.2.2 k kn
  have km := fr.input_mem_of_pairMember (ka.elim fun p h => ⟨p,h.1,ur p h.2⟩)
  have equiv := kq_join_bit_restrict_l Z (N := N) (o := o) hw table nw kn cv.1 fr.1 ur
  obtain ⟨q,hq,qs⟩ := (cs.2.2 k km d dw).mpr
    ((or_congr (and_congr_right fun _ => equiv) (and_congr_right fun _ => not_congr equiv)).mp
      ((cv.2.2 k kn d dw).mp ⟨p,kp,hp⟩))
  exact kpair_unique_l M Z.1 hq kp ▸ qs

end YesMetaZFC.SetTheory.Pmax
