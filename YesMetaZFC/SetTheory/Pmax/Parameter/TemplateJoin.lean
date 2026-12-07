import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePacking
import YesMetaZFC.SetTheory.Descriptive.Coding.PrefixMap
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons

section _merged_0_TemplateJoinPrefix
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
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
    obtain_dep ⟨iw,lw,il⟩ := (table i l k).mp il
    obtain_dep ⟨jw,yw,jy⟩ := (table j y l).mp jy
    have bound j' (hj : M.mem j' j) := oc_pair_right_bound_l I Z hw iw lw il j'
      (oc_pair_left_bound_l I Z hw jw yw jy j' hj)
    exact ordinal_down_l K (ow.mem jw) (ow.mem nw) bound kn
  have prior {i l p m : M.Domain} (il : Kq_pair_d L J i l k) (pm : Kq_pair_d L J p l m)
      (sp : M.SuccessorOf i p) : M.mem m n := by
    obtain_dep ⟨iw,lw,il⟩ := (table i l k).mp il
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
  obtain_dep ⟨v,fv,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := n) (target := ω)
    (fun k kn => by
      by_cases yes : Kq_join_bit_d ω L J N o u k
      · obtain_dep ⟨d,step,_⟩ := choose k kn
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
  obtain_dep ⟨g,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun u uF => by
      obtain_dep ⟨n,nw,fu⟩ := (space u).mp uF
      obtain_dep ⟨v,cert⟩ := kq_join_word_l Z hw ow nw (fn0_of_function_l K fu)
      exact ⟨v,(sat u v).mpr ⟨n,nw,cert⟩⟩)
    (fun u _ v v' hv hv' => by
      obtain_dep ⟨n,_,fu,fv,cv⟩ := (sat u v).mp hv
      obtain_dep ⟨m,_,fu',fv',cv'⟩ := (sat u v').mp hv'
      have eq := (fn0_function_l K fu').2.1.eq Z.1 (fn0_function_l K fu).2.1
      subst m
      exact fv.ext_l Z.1 fv' fun k kn => by
        obtain_dep ⟨d,dw,kd⟩ := fv.2.1 k kn
        exact ⟨d,kd,(cv' k kn d dw).mpr ((cv k kn d dw).mp kd)⟩)
    (fun u v _ hv => by
      obtain_dep ⟨n,nw,_,fv,_⟩ := (sat u v).mp hv
      exact (space v).mpr ⟨n,nw,fn0_function_l K fv⟩)
  have read u v n (uv : Rd_entry_d u v g) (_ : M.mem n ω) (fu : Fn0_d n ω u) :
      Kq_join_prefix_d ω L J N o n u v := by
    obtain_dep ⟨m,_,cert⟩ := (sat u v).mp ((graph u v).mp uv).2
    have eq := (fn0_function_l K cert.1).2.1.eq Z.1 (fn0_function_l K fu).2.1
    exact eq ▸ cert
  refine ⟨g,⟨fn,fun u v n uv nw fu => (read u v n uv nw fu).2.1,?_⟩,read⟩
  intro u v r s uv rs ur
  obtain_dep ⟨n,nw,fu⟩ := (space u).mp (fn.input_mem_of_pairMember uv)
  obtain_dep ⟨m,mw,fr⟩ := (space r).mp (fn.input_mem_of_pairMember rs)
  have cv := read u v n uv nw (fn0_of_function_l K fu)
  have cs := read r s m rs mw (fn0_of_function_l K fr)
  intro p hp
  obtain_dep ⟨k,kn,d,dw,kp⟩ := cv.2.1.1 p hp
  obtain_dep ⟨a,_,ka⟩ := fu.2.2 k kn
  have km := fr.input_mem_of_pairMember (ka.elim fun p h => ⟨p,h.1,ur p h.2⟩)
  have equiv := kq_join_bit_restrict_l Z (N := N) (o := o) hw table nw kn cv.1 fr.1 ur
  obtain_dep ⟨q,hq,qs⟩ := (cs.2.2 k km d dw).mpr
    ((or_congr (and_congr_right fun _ => equiv) (and_congr_right fun _ => not_congr equiv)).mp
      ((cv.2.2 k kn d dw).mp ⟨p,kp,hp⟩))
  exact kpair_unique_l M Z.1 hq kp ▸ qs

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplateJoinPrefix

section _merged_1_TemplateJoin
/-! # 同一个前缀图读取实际首项拼接后的原载荷 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem kq_digit_iff_l {ω L N a b d : M.Domain} (prod : M.IsCartesianProduct I L ω ω)
    (digits : Npair_d I ω N) : Kq_pair_d L N a b d ↔ Np_d I N a b d := by
  obtain_dep ⟨C,pc,fn⟩ := digits
  have eq := Z.1.eq_of_same_members C L fun u => (pc u).trans (prod u).symm
  subst C
  exact ⟨fun ⟨u,_,tag,ud⟩ => ⟨u,tag,ud⟩,
    fun ⟨u,tag,ud⟩ => ⟨u,fn.1.1.input_mem_of_pairMember ud,tag,ud⟩⟩

/-- 原尾列载荷及新首项的配对实数按同一有限位规则得到原拼接载荷。 -/
theorem kq_join_bit_cons_l {ω L J N o x y r s t z k : M.Domain}
    (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (fy : Fn0_d ω ω y)
    (rp : Rp_d I N x y r) (cons : Cons_d I o y s t)
    (tail : Rs_pack_d I ω s x) (joined : Rs_pack_d I ω t z) (kw : M.mem k ω) :
    Kq_join_bit_d ω L J N o r k ↔ ∃ d, M.SuccessorOf d k ∧ Rd_entry_d k d z := by
  have ow₀ := hw.isOrdinal K
  have digit₀ a b d := kq_digit_iff_l Z (a := a) (b := b) (d := d) prod digits
  have coord (i a b : M.Domain) :
      (∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔ Rd_entry_d i a x ∧ Rd_entry_d i b y := by
    constructor
    · rintro ⟨d,_,ab,id⟩
      obtain_dep ⟨a',b',ia,ib,ab'⟩ := (rp.2 i d).mp id
      obtain ⟨rfl,rfl⟩ := np_injective_l I digits ((digit₀ a b d).mp ab) ab'
      exact ⟨ia,ib⟩
    · rintro ⟨ia,ib⟩
      obtain_dep ⟨d,dw,ab⟩ := np_total_l I digits (tail.1.1.bound_l ia).2 (fy.bound_l ib).2
      exact ⟨d,dw,(digit₀ a b d).mpr ab,(rp.2 i d).mpr ⟨a,b,ia,ib,ab⟩⟩
  have at_y i b : (∃ a, M.mem a ω ∧ ∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔
      Rd_entry_d i b y := by
    refine ⟨fun ⟨a,_,h⟩ => ((coord i a b).mp h).2,fun ib => ?_⟩
    obtain_dep ⟨a,aw,ia⟩ := tail.1.1.2.1 i (fy.bound_l ib).1
    exact ⟨a,aw,(coord i a b).mpr ⟨ia,ib⟩⟩
  have at_x i a : (∃ b, M.mem b ω ∧ ∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔
      Rd_entry_d i a x := by
    refine ⟨fun ⟨b,_,h⟩ => ((coord i a b).mp h).1,fun ia => ?_⟩
    obtain_dep ⟨b,bw,ib⟩ := fy.2.1 i (tail.1.1.bound_l ia).1
    exact ⟨b,bw,(coord i a b).mpr ⟨ia,ib⟩⟩
  rw [joined.2 k]
  constructor
  · rintro ⟨i,iw,l,lw,il,choice⟩
    have ik := ((table i l k).mp il).2.2
    refine_pack ⟨kw,i,iw,l,lw,ik,?_⟩
    rcases choice with head | rest
    · obtain_dep ⟨e,j,jw,b,bw,a,aw,d,dw,jb,ab,jd⟩ := head
      exact_pack ⟨y,j,b,(cons.2 i y).mpr (.inl ⟨e,rfl⟩),(at_y j b).mp ⟨a,aw,d,dw,ab,jd⟩,((table j b l).mp jb).2.2⟩
    · obtain_dep ⟨p,pw,m,mw,a,aw,c,cw,d,dw,step,pm,sm,ac,md⟩ := rest
      obtain_dep ⟨_,p',_,l',_,pm',cell⟩ := (tail.2 m).mp ⟨a,sm,(at_x m a).mp ⟨c,cw,d,dw,ac,md⟩⟩
      obtain_dep ⟨ep,el⟩ := oc_pair_injective_l I Z ((table p l m).mp pm).2.2 pm'
      subst p' l'
      obtain_dep ⟨b,j,d,pb,jd,h⟩ := cell
      exact_pack ⟨b,j,d,(cons.2 i b).mpr (.inr ⟨p,pb,step⟩),jd,h⟩
  · rintro ⟨_,i,iw,l,lw,il,a,j,b,ia,jb,jbl⟩
    refine_pack ⟨i,iw,l,lw,(table i l k).mpr ⟨iw,lw,il⟩,?_⟩
    rcases (cons.2 i a).mp ia with ⟨e,ea⟩ | ⟨p,pa,step⟩
    · subst a
      obtain_dep ⟨jw,bw⟩ := fy.bound_l jb
      obtain_dep ⟨c,cw,d,dw,cb,jd⟩ := (at_y j b).mpr jb
      exact .inl ⟨e,j,jw,b,bw,c,cw,d,dw,(table j b l).mpr ⟨jw,bw,jbl⟩,cb,jd⟩
    · have pw := ow₀.transitive i iw p step.predecessor_mem
      obtain_dep ⟨m,pm⟩ := oc_pair_exists_l I Z (ow₀.mem pw) (ow₀.mem lw)
      have mw := oc_pair_natural_l I Z hw pw lw pm
      obtain_dep ⟨c,sc,mc⟩ := (tail.2 m).mpr ⟨mw,p,pw,l,lw,pm,a,j,b,pa,jb,jbl⟩
      obtain_dep ⟨b,bw,d,dw,cb,md⟩ := (at_x m c).mpr mc
      exact .inr ⟨p,pw,m,mw,c,(tail.1.1.bound_l mc).2,b,bw,d,dw,
        step,(table p l m).mpr ⟨pw,lw,pm⟩,sc,cb,md⟩

/-- 任何拥有同一图的模型都可求值，输入实数和参数列可以在该模型中新出现。 -/
theorem kq_join_eval_l {ω L J N o F g x y r s t z : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ a, ¬ M.mem a o)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (space : Fseq_space_d I ω ω F) (gmap : Pf_map_d I ω F g)
    (read : ∀ u v n, Rd_entry_d u v g → M.mem n ω → Fn0_d n ω u → Kq_join_prefix_d ω L J N o n u v)
    (fr : Fn0_d ω ω r) (fy : Fn0_d ω ω y) (rp : Rp_d I N x y r)
    (cons : Cons_d I o y s t) (tail : Rs_pack_d I ω s x) (joined : Rs_pack_d I ω t z) :
    Pf_eval_d g r z := by
  intro u v uv ur p pv
  obtain_dep ⟨n,nw,fu⟩ := (space u).mp (gmap.function.input_mem_of_pairMember uv)
  have law := read u v n uv nw (fn0_of_function_l K fu)
  obtain_dep ⟨k,kn,d,dw,tag⟩ := law.2.1.1 p pv
  have kw := (hw.isOrdinal K).transitive n nw k kn
  have bit := (kq_join_bit_restrict_l Z (N := N) (o := o) hw table nw kn law.1 (fn0_function_l K fr).1 ur).trans
    (kq_join_bit_cons_l Z hw prod digits table fy rp cons tail joined kw)
  have hit : Rd_entry_d k d z := by
    rcases (law.2.2 k kn d dw).mp ⟨p,tag,pv⟩ with ⟨step,h⟩ | ⟨ed,no⟩
    · obtain_dep ⟨e,se,ke⟩ := bit.mp h
      exact se.eq Z.1 step ▸ ke
    · subst d
      obtain_dep ⟨e,_,ke⟩ := joined.1.1.2.1 k kw
      rcases joined.1.2 k e ke with he | se
      · exact (Z.1.eq_of_same_members e o (fun a => iff_of_false (he a) (zero a))) ▸ ke
      · exact (no (bit.mpr ⟨e,se,ke⟩)).elim
  obtain_dep ⟨p',tag',pz⟩ := hit
  exact kpair_unique_l M Z.1 tag' tag ▸ pz

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateJoin
