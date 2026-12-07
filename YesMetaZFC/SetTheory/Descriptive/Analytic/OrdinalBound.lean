import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 有限读取的解析序关系共享实际下降秩 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Ab_address0_d / ab_address0_m (P J a b k) in M using (Extensional M) :=
  ⟪∃ p ∈ P, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(p,k,J)⟫

theorem ab_address0_delta_l {n} (P J a b k : Term n) : (ab_address0_m P J a b k).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

/-- 第二列记录下降坐标。第一列尚未读取的位留给后续节点检验。 -/
set_predicate Ab_word0_d / ab_word0_m (ω P J one B s t) in M using (Extensional M) :=
  ⟪Af_avoid_d(B,s) ∧ ∀ i ∈ ω, ∀ j ∈ ω, ∀ a ∈ ω, ∀ b ∈ ω, ∀ k ∈ ω, ∀ v ∈ ω,
    KP.succ0_sat_l(j,i) → rd_entry0_sat_l(i,b,t) → rd_entry0_sat_l(j,a,t) →
    Ab_address0_d(P,J,a,b,k) → rd_entry0_sat_l(k,v,s) → Formula.satisfies_extensionalEq_iff_eq(v,one)⟫

theorem ab_word0_delta_l {n} (ω P J one B s t : Term n) : (ab_word0_m ω P J one B s t).IsDelta0 :=
  .conj (af_avoid_delta_l ..) <| .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .forallMem _ <| .forallMem _ <| .imp (KP.succ0_delta_l ..) <| .imp (rd_entry0_delta_l ..) <|
      .imp (rd_entry0_delta_l ..) <| .imp (ab_address0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (.atom ..)

set_predicate Ab_node0_d / ab_node0_m (ω L P J one B u) in M using (Extensional M) :=
  ⟪∃ s ∈ L, ∃ t ∈ L, kpair0_sat_l(u,s,t) ∧ Ab_word0_d(ω,P,J,one,B,s,t)⟫

theorem ab_node0_delta_l {n} (ω L P J one B u : Term n) : (ab_node0_m ω L P J one B u).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ab_word0_delta_l ..)))

/-- 两个坐标同时延长一步，任一无限下降链会读尽两份全长函数。 -/
set_predicate Ab_step0_d / ab_step0_m (ω L u v) in M using (Extensional M) :=
  ⟪∃ s ∈ L, ∃ t ∈ L, ∃ s' ∈ L, ∃ t' ∈ L,
    kpair0_sat_l(u,s,t) ∧ kpair0_sat_l(v,s',t') ∧ Tb_step_d(ω,ω,s,s') ∧ Tb_step_d(ω,ω,t,t')⟫

theorem ab_step0_delta_l {n} (ω L u v : Term n) : (ab_step0_m ω L u v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.conj (tb_step_delta_l ..) (tb_step_delta_l ..)))))))

/-- 涵盖全部有限节点的一个实际有界秩。 -/
structure Ab_rank_d (ω L P J one B U δ F : M.Domain) : Prop where
  node : ∀ u, M.mem u U ↔ Ab_node0_d ω L P J one B u
  ordinal : M.IsOrdinal δ
  function : Fn0_d U δ F
  decrease : ∀ u v a b, Rd_entry_d u a F → Rd_entry_d v b F → Ab_step0_d ω L u v → M.mem b a

section Rank
variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private noncomputable def ab_projection_m (right : Bool) : BinarySchema 3 where
  code := closedₛ[by cases right <;> simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,kpair0_m]] Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5)
    (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
      (if right then kpair0_m (.bound 1) .newest (.bound 2) else kpair0_m (.bound 1) (.bound 2) .newest)))

include Z in
private theorem ab_projection_l {ω L U Q : M.Domain} (q : Fn0_d ω U Q)
    (owned : ∀ u, M.mem u U → ∃ s, M.mem s L ∧ ∃ t, M.mem t L ∧ KPair_d M u s t)
    (right : Bool) :
    ∃ H, Fn0_d ω L H ∧ ∀ i b, Rd_entry_d i b H ↔
      ∃ u c, Rd_entry_d i u Q ∧ M.mem c L ∧ (if right then KPair_d M u c b else KPair_d M u b c) := by
  let ρ : Env M 3 := ⟨fun i => [Q,U,L].get i,fun _ => U⟩
  have sat i b : (ab_projection_m right).denote ρ i b ↔
      ∃ u, M.mem u U ∧ ∃ c, M.mem c L ∧ Rd_entry_d i u Q ∧
        (if right then KPair_d M u c b else KPair_d M u b c) := by
    cases right <;> simp [ab_projection_m,schema_eval,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]
    all_goals rfl
  obtain_dep ⟨H,h,edge⟩ := ZF.exists_setFunctionFromTo_of_denote Z I (ab_projection_m right) ρ
    (source := ω) (target := L) (fun i iω => by
      obtain_dep ⟨u,uU,iu⟩ := q.2.1 i iω
      obtain_dep ⟨s,sL,t,tL,pair⟩ := owned u uU
      cases right
      · exact ⟨s,(sat i s).mpr ⟨u,uU,t,tL,iu,pair⟩⟩
      · exact ⟨t,(sat i t).mpr ⟨u,uU,s,sL,iu,pair⟩⟩) (fun i iω a b h g => by
      obtain_dep ⟨u,uU,s,_,iu,h⟩ := (sat i a).mp h
      obtain_dep ⟨v,vU,t,_,iv,g⟩ := (sat i b).mp g
      have eq := q.2.2 i iω u uU v vU iu iv
      subst v
      cases right
      · exact (kpair_injective_l M h g).1
      · exact (kpair_injective_l M h g).2) (fun i b iω hb => by
      obtain_dep ⟨u,uU,c,_,_,tag⟩ := (sat i b).mp hb
      obtain_dep ⟨s,sL,t,tL,pair⟩ := owned u uU
      cases right
      · exact (kpair_injective_l M pair tag).1 ▸ sL
      · exact (kpair_injective_l M pair tag).2 ▸ tL)
  refine ⟨H,fn0_of_function_l K h,fun i b => (edge i b).trans ?_⟩
  exact ⟨fun ⟨_,t⟩ => ((sat i b).mp t).elim fun u ⟨_,c,cL,iu,tag⟩ => ⟨u,c,iu,cL,tag⟩,
    fun ⟨u,c,iu,cL,tag⟩ => ⟨(q.bound_l iu).1,(sat i b).mpr ⟨u,(q.bound_l iu).2,c,cL,iu,tag⟩⟩⟩

/-- 固定禁止词和关系读取地址，一次分离全部候选的下降树，并得到可数秩。
    无无限下降只对通过原禁止词的全长实数检查。 -/
theorem ab_rank_exists_l {ω L P J one B : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (words : Fseq_space_d I ω ω L) (prod : M.IsCartesianProduct I P ω ω)
    (coding : M.IsSetFunctionFromTo I J P ω) (forbidden : M.MemberSubset B L)
    (no : ∀ f g, Fn0_d ω ω f → Af_avoid_d B f → Fn0_d ω ω g →
      ¬ (∀ i j a b, M.SuccessorOf j i → Rd_entry_d i b g → Rd_entry_d j a g →
          ∃ k, Ab_address0_d P J a b k ∧ Rd_entry_d k one f)) :
    ∃ U δ F, Ab_rank_d ω L P J one B U δ F ∧ M.CardinalLessOrEqual I δ ω := by
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ab_node0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ ab_node0_delta_l .. }
  let ρ : Env M 6 := ⟨fun i => [ω,L,P,J,one,B].get i,fun _ => L⟩
  obtain_dep ⟨V,box⟩ := KP.kprod_exists_l K L L
  obtain_dep ⟨U,cut⟩ := KP.separation_exists_d K φ ρ V
  have node u : M.mem u U ↔ Ab_node0_d ω L P J one B u := by
    refine ((cut u).trans (and_congr_right fun _ => readₛ ab_node0_sat_l (hE := Z.1) ..)).trans ⟨And.right,?_⟩
    rintro ⟨s,sL,t,tL,tag,h⟩
    exact_pack ⟨(box u).mpr ⟨s,sL,t,tL,tag⟩,s,sL,t,tL,tag,h⟩
  let ψ : Delta0BinarySchema 2 := {
    code := closedₛ ab_step0_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ ab_step0_delta_l .. }
  let σ : Env M 2 := ⟨Fin.cases ω (fun _ => L),fun _ => L⟩
  obtain_dep ⟨R,edge⟩ := rw_rel_exists_l K ψ σ U
  have rel v u : Rd_entry_d v u R ↔ M.mem v U ∧ M.mem u U ∧ Ab_step0_d ω L u v :=
    (edge.entry_l K).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ ab_step0_sat_l (hE := Z.1) ..)
  have wf : Wf_rel_d U R := wf_of_no_desc_l Z dc (fun Q q desc => by
    have own u (uU : M.mem u U) : ∃ s, M.mem s L ∧ ∃ t, M.mem t L ∧ KPair_d M u s t := by
      obtain_dep ⟨s,sL,t,tL,tag,_⟩ := (node u).mp uU
      exact ⟨s,sL,t,tL,tag⟩
    obtain_dep ⟨S,sFn,sRead⟩ := ab_projection_l Z q own false
    obtain_dep ⟨T,tFn,tRead⟩ := ab_projection_l Z q own true
    have word t (h : M.mem t L) : ∃ n, M.mem n ω ∧ Fn0_d n ω t :=
      ((words t).mp h).imp fun _ h => ⟨h.1,fn0_of_function_l K h.2⟩
    have advance {right : Bool} {D} (read : ∀ i b, Rd_entry_d i b D ↔
        ∃ u c, Rd_entry_d i u Q ∧ M.mem c L ∧ (if right then KPair_d M u c b else KPair_d M u b c)) :
        ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s D → Rd_entry_d j t D → Tb_step_d ω ω s t := by
      intro i j s t ij is jt
      obtain_dep ⟨u,c,iu,_,tag⟩ := (read i s).mp is
      obtain_dep ⟨v,e,jv,_,tag'⟩ := (read j t).mp jt
      obtain_dep ⟨a,_,b,_,a',_,b',_,old,new,sa,sb⟩ := ((rel v u).mp (desc i j u v ij iu jv)).2.2
      cases right
      · exact (kpair_injective_l M old tag).1 ▸ (kpair_injective_l M new tag').1 ▸ sa
      · exact (kpair_injective_l M old tag).2 ▸ (kpair_injective_l M new tag').2 ▸ sb
    have sNext := advance (right := false) sRead
    have tNext := advance (right := true) tRead
    have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
    obtain_dep ⟨f,ff,fs⟩ := aw_path_union_l Z.1 sep
      hw (hw.isOrdinal K) prod word sFn sNext
    obtain_dep ⟨g,gg,gs⟩ := aw_path_union_l Z.1 sep
      hw (hw.isOrdinal K) prod word tFn tNext
    have sLen := aw_path_length_l Z.1 sep hw (hw.isOrdinal K) sFn sNext
    have tLen := aw_path_length_l Z.1 sep hw (hw.isOrdinal K) tFn tNext
    have atNode i (iw : M.mem i ω) : ∃ s t, Rd_entry_d i s S ∧ Rd_entry_d i t T ∧ Ab_word0_d ω P J one B s t := by
      obtain_dep ⟨u,uU,iu⟩ := q.2.1 i iw
      obtain_dep ⟨s,sL,t,tL,tag,pass⟩ := (node u).mp uU
      exact ⟨s,t,(sRead i s).mpr ⟨u,t,iu,tL,tag⟩,(tRead i t).mpr ⟨u,s,iu,sL,tag⟩,pass⟩
    have avoid : Af_avoid_d B f := by
      intro b bB bf
      obtain_dep ⟨m,mω,bFn⟩ := word b (forbidden b bB)
      obtain_dep ⟨s,t,ms,mt,pass⟩ := atNode m mω
      apply pass.1 b bB
      intro p pb
      obtain_dep ⟨i,im,a,_,tag⟩ := bFn.1 p pb
      obtain_dep ⟨n,nω,sF⟩ := word s (sFn.bound_l ms).2
      obtain_dep ⟨v,_,iv⟩ := sF.2.1 i ((sLen m s ms).1 n nω sF i im)
      obtain_dep ⟨e,cp,ep⟩ := iv
      have vF : Rd_entry_d i v f := ⟨e,cp,(fs e).mpr ⟨m,s,ms,ep⟩⟩
      have eq := (fn0_function_l K ff).1.2 i v a vF ⟨p,tag,bf p pb⟩
      exact kpair_unique_l M Z.1 (eq ▸ cp) tag ▸ ep
    apply no f g ff avoid gg
    intro i j a b ij ib ja
    obtain_dep ⟨p,tag⟩ := (I).total a b
    have pP := (prod p).mpr ⟨a,(gg.bound_l ja).2,b,(gg.bound_l ib).2,tag⟩
    obtain_dep ⟨k,kω,pk⟩ := coding.2.2 p pP
    have addr : Ab_address0_d P J a b k := ⟨p,pP,tag,pk⟩
    obtain_dep ⟨m,mω,jm,km⟩ : ∃ m, M.mem m ω ∧ M.mem j m ∧ M.mem k m := by
      rcases (hw.isOrdinal K).wellOrder.linear.compare j (gg.bound_l ja).1 k kω with same | jk | kj
      · obtain_dep ⟨m,km,mω⟩ := hw.1.2 k kω
        exact ⟨m,mω,(Z.1.eq_of_same_members j k same).symm ▸ km.predecessor_mem,km.predecessor_mem⟩
      · obtain_dep ⟨m,km,mω⟩ := hw.1.2 k kω
        exact ⟨m,mω,((hw.isOrdinal K).mem mω).transitive k km.predecessor_mem j jk,km.predecessor_mem⟩
      · obtain_dep ⟨m,jm,mω⟩ := hw.1.2 j (gg.bound_l ja).1
        exact ⟨m,mω,jm.predecessor_mem,((hw.isOrdinal K).mem mω).transitive j jm.predecessor_mem k kj⟩
    obtain_dep ⟨s,t,ms,mt,pass⟩ := atNode m mω
    obtain_dep ⟨n,nω,sF⟩ := word s (sFn.bound_l ms).2
    obtain_dep ⟨l,lω,tF⟩ := word t (tFn.bound_l mt).2
    obtain_dep ⟨v,vω,kv⟩ := sF.2.1 k ((sLen m s ms).1 n nω sF k km)
    have jt := (tLen m t mt).1 l lω tF j jm
    have it := ((hw.isOrdinal K).mem lω).transitive j jt i ij.predecessor_mem
    obtain_dep ⟨a',_,ja'⟩ := tF.2.1 j jt
    obtain_dep ⟨b',_,ib'⟩ := tF.2.1 i it
    have inUnion {x y} (h : Rd_entry_d x y t) : Rd_entry_d x y g := by
      obtain_dep ⟨p,tag,hp⟩ := h
      exact ⟨p,tag,(gs p).mpr ⟨m,t,mt,hp⟩⟩
    have aa := (fn0_function_l K gg).1.2 j a' a (inUnion ja') ja
    have bb := (fn0_function_l K gg).1.2 i b' b (inUnion ib') ib
    have eq := pass.2 i (gg.bound_l ib).1 j (gg.bound_l ja).1 a (gg.bound_l ja).2 b (gg.bound_l ib).2
      k kω v vω ij (bb ▸ ib') (aa ▸ ja') addr kv
    obtain_dep ⟨e,tag,ep⟩ := kv
    exact ⟨k,addr,eq ▸ ⟨e,tag,(fs e).mpr ⟨m,s,ms,ep⟩⟩⟩)
  obtain_dep ⟨id,ident⟩ := ZF.exists_identityBijection Z I ω
  have small := ZF.countable_fseq_l I Z hw ⟨id,ident.1⟩ words
  have uV : M.MemberSubset U V := fun u h => ((cut u).mp h).1
  obtain_dep ⟨i,idx⟩ := ZF.exists_inclusionInjection Z I uV
  obtain_dep ⟨j,jdx⟩ := ZF.countable_product_l I Z hw small small box
  have size := ZF.exists_compositionInjection Z I idx jdx
  obtain_dep ⟨δ,F,ord,small,fn,rank⟩ := wr_countable_l I Z hw wf size
  exact ⟨U,δ,F,⟨node,ord,fn0_of_function_l K fn,fun u v a b ua vb step =>
    ((rank.2.2 u a ua).2 b).mpr ⟨v,b,fn.input_mem_of_pairMember vb,
      (rel v u).mpr ⟨fn.input_mem_of_pairMember vb,fn.input_mem_of_pairMember ua,step⟩,vb,.inl rfl⟩⟩,small⟩

/-- 固定一个通过检验的实数。任意实际序数的保序编号迫使该序数严格低于共同秩界。 -/
theorem Ab_rank_d.bounds_l {ω L P J one B U δ F f β h : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (words : Fseq_space_d I ω ω L) (rank : Ab_rank_d ω L P J one B U δ F)
    (coding : M.IsSetFunctionFromTo I J P ω) (ff : Fn0_d ω ω f) (ok : Af_avoid_d B f) (ord : M.IsOrdinal β)
    (num : Fn0_d β ω h)
    (order : ∀ x y a b, M.mem y x → Rd_entry_d y a h → Rd_entry_d x b h →
      ∃ k, Ab_address0_d P J a b k ∧ Rd_entry_d k one f) : M.mem β δ := by
  let Good (t : M.Domain) := ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i b t → Rd_entry_d j a t →
    ∃ k, Ab_address0_d P J a b k ∧ Rd_entry_d k one f
  have ow := hw.isOrdinal K
  have extend {s n a} (nω : M.mem n ω) (sF : Fn0_d n ω s) (aω : M.mem a ω) :
      ∃ s' n', M.mem n' ω ∧ M.SuccessorOf n' n ∧ Fn0_d n' ω s' ∧ Tb_step_d ω ω s s' ∧
        ∀ i b, Rd_entry_d i b s' ↔ Rd_entry_d i b s ∨ (i = n ∧ b = a) := by
    obtain_dep ⟨n',sn,n'ω⟩ := hw.1.2 n nω
    have fs := fn0_function_l K sF
    obtain_dep ⟨s',seq,read⟩ := Structure.IsSequenceOfLength.exists_append K I
      ⟨ow.mem nω,fs.1,fs.2.1⟩ (ow.mem n'ω) sn (value := a)
    have fS : Fn0_d n' ω s' := fn0_of_function_l K ⟨seq.2.1,seq.2.2,fun i hi => by
      rcases (sn i).mp hi with lt | eq
      · obtain_dep ⟨b,bω,ib⟩ := sF.2.1 i lt
        exact ⟨b,bω,(read i b).mpr (.inl ib)⟩
      · exact ⟨a,aω,(read i a).mpr (.inr ⟨Z.1.eq_of_same_members i n eq,rfl⟩)⟩⟩
    have sub : M.MemberSubset s s' := by
      intro p hp
      obtain_dep ⟨i,_,b,_,tag⟩ := sF.1 p hp
      obtain_dep ⟨q,tag',hq⟩ := (read i b).mpr (.inl ⟨p,tag,hp⟩)
      exact kpair_unique_l M Z.1 tag' tag ▸ hq
    exact_pack ⟨s',n',n'ω,sn,fS,⟨n,nω,n',n'ω,sF,fS,sn,sub⟩,read⟩
  have pred {n i j} (ord : M.IsOrdinal n) (ni : M.SuccessorOf n i) (nj : M.SuccessorOf n j) : i = j := by
    rcases ord.wellOrder.linear.compare i ni.predecessor_mem j nj.predecessor_mem with same | ij | ji
    · exact Z.1.eq_of_same_members i j same
    · rcases (ni j).mp nj.predecessor_mem with ji | eq
      · exact (KP.mem_irrefl_d K j ((ord.mem nj.predecessor_mem).transitive i ij j ji)).elim
      · exact (Z.1.eq_of_same_members j i eq).symm
    · rcases (nj i).mp ni.predecessor_mem with ij | eq
      · exact (KP.mem_irrefl_d K i ((ord.mem ni.predecessor_mem).transitive j ji i ij)).elim
      · exact Z.1.eq_of_same_members i j eq
  have pass {s t : M.Domain} (sf : M.MemberSubset s f) (gt : Good t) : Ab_word0_d ω P J one B s t := by
    refine ⟨fun b hb sub => ok b hb (fun p hp => sf p (sub p hp)),?_⟩
    intro i iw j jw a aw b bw k kw v vw ij ib ja addr kv
    obtain_dep ⟨l,al,lf⟩ := gt i j a b ij ib ja
    have same : k = l := by
      obtain_dep ⟨p,_,tag,pk⟩ := addr
      obtain_dep ⟨q,_,tag',ql⟩ := al
      exact coding.1.2 p k l pk ((kpair_unique_l M Z.1 tag' tag) ▸ ql)
    obtain_dep ⟨p,tag,hp⟩ := kv
    exact (fn0_function_l K ff).1.2 k v one ⟨p,tag,sf p hp⟩ (same.symm ▸ lf)
  have push {s t n m a u r} (nω : M.mem n ω) (mω : M.mem m ω)
      (sF : Fn0_d n ω s) (tF : Fn0_d m ω t) (sf : M.MemberSubset s f) (gt : Good t)
      (aw : M.mem a ω) (tag : KPair_d M u s t) (ur : Rd_entry_d u r F)
      (after : ∀ i b, M.SuccessorOf m i → Rd_entry_d i b t → ∃ k, Ab_address0_d P J a b k ∧ Rd_entry_d k one f) :
      ∃ s' t' n' m' v r', M.mem n' ω ∧ M.mem m' ω ∧ M.SuccessorOf m' m ∧
        Fn0_d n' ω s' ∧ Fn0_d m' ω t' ∧ M.MemberSubset s' f ∧ Good t' ∧ Rd_entry_d m a t' ∧
        KPair_d M v s' t' ∧ Rd_entry_d v r' F ∧ M.mem r' r := by
    obtain_dep ⟨b,bω,nb⟩ := ff.2.1 n nω
    obtain_dep ⟨s',n',n'ω,_,sF',ss',readS⟩ := extend nω sF bω
    obtain_dep ⟨t',m',m'ω,ms,tF',tt',readT⟩ := extend mω tF aw
    have sf' : M.MemberSubset s' f := by
      intro p hp
      obtain_dep ⟨i,_,x,_,tag⟩ := sF'.1 p hp
      have ix : Rd_entry_d i x f := ((readS i x).mp ⟨p,tag,hp⟩).elim
        (fun ⟨q,pair,hq⟩ => ⟨q,pair,sf q hq⟩) (fun ⟨hi,hx⟩ => hi.symm ▸ hx.symm ▸ nb)
      obtain_dep ⟨q,tag',hq⟩ := ix
      exact kpair_unique_l M Z.1 tag' tag ▸ hq
    have old {i x} (im : M.mem i m) (ix : Rd_entry_d i x t') : Rd_entry_d i x t :=
      ((readT i x).mp ix).elim id (fun ⟨eq,_⟩ => (KP.mem_irrefl_d K m (eq ▸ im)).elim)
    have good : Good t' := by
      intro i j x y ij iy jx
      rcases (readT j x).mp jx with jx | ⟨rfl,rfl⟩
      · have jm := (tF.bound_l jx).1
        have im := (ow.mem mω).transitive j jm i ij.predecessor_mem
        exact gt i j x y ij (old im iy) jx
      · exact after i y ij (old ij.predecessor_mem iy)
    obtain_dep ⟨v,pair⟩ := (I).total s' t'
    have sL := (words s).mpr ⟨n,nω,fn0_function_l K sF⟩
    have tL := (words t).mpr ⟨m,mω,fn0_function_l K tF⟩
    have sL' := (words s').mpr ⟨n',n'ω,fn0_function_l K sF'⟩
    have tL' := (words t').mpr ⟨m',m'ω,fn0_function_l K tF'⟩
    have vU := (rank.node v).mpr ⟨s',sL',t',tL',pair,pass sf' good⟩
    obtain_dep ⟨r',_,vr⟩ := rank.function.2.1 v vU
    exact_pack ⟨s',t',n',m',v,r',n'ω,m'ω,ms,sF',tF',sf',good,(readT m a).mpr (.inr ⟨rfl,rfl⟩),pair,vr,
      rank.decrease u v r r' ur vr ⟨s,sL,t,tL,s',sL',t',tL',tag,pair,ss',tt'⟩⟩
  have lower (x : M.Domain) : M.mem x β → ∀ s t n m i a u r,
      M.mem n ω → M.mem m ω → M.SuccessorOf m i → Fn0_d n ω s → Fn0_d m ω t →
      M.MemberSubset s f → Good t → Rd_entry_d x a h → Rd_entry_d i a t →
      KPair_d M u s t → Rd_entry_d u r F → M.MemberSubset x r := by
    induction x using wf.induction with
    | h x ih =>
      intro xβ s t n m i a u r nω mω mi sF tF sf gt xa ia tag ur y yx
      have yβ := ord.transitive x xβ y yx
      obtain_dep ⟨b,bω,yb⟩ := num.2.1 y yβ
      have last j c (mj : M.SuccessorOf m j) (jc : Rd_entry_d j c t) :
          ∃ k, Ab_address0_d P J b c k ∧ Rd_entry_d k one f := by
        have eq := pred (ow.mem mω) mi mj
        subst j
        have e := (fn0_function_l K tF).1.2 i a c ia jc
        exact e ▸ order x y b a yx yb xa
      obtain_dep ⟨s',t',n',m',v,r',n'ω,m'ω,ms,sF',tF',sf',gt',mb,pair,vr,rr⟩ :=
        push nω mω sF tF sf gt bω tag ur last
      have sub := ih y yx yβ s' t' n' m' m b v r' n'ω m'ω ms sF' tF' sf' gt' yb mb pair vr
      exact ordinal_down_l K (ord.mem yβ) (rank.ordinal.mem (rank.function.bound_l ur).2) sub rr
  obtain_dep ⟨z,zero,zω⟩ := hw.1.1
  have zF := fn0_of_function_l K (ds_empty_fun_l I (X := ω) zero)
  have zL := (words z).mpr ⟨z,zω,fn0_function_l K zF⟩
  have sf : M.MemberSubset z f := fun p hp => (zero p hp).elim
  have gt : Good z := fun _ _ _ _ _ ib _ => (zero _ (zF.bound_l ib).1).elim
  obtain_dep ⟨u,tag⟩ := (I).total z z
  obtain_dep ⟨r,rδ,ur⟩ := rank.function.2.1 u ((rank.node u).mpr ⟨z,zL,z,zL,tag,pass sf gt⟩)
  have sub : M.MemberSubset β r := by
    intro x xβ
    obtain_dep ⟨a,aω,xa⟩ := num.2.1 x xβ
    obtain_dep ⟨s,t,n,m,v,b,nω,mω,ms,sF,tF,sf,gt,za,pair,vb,br⟩ :=
      push zω zω zF zF sf gt aω tag ur (fun i _ si _ => (zero i si.predecessor_mem).elim)
    have low := lower x xβ s t n m z a v b nω mω ms sF tF sf gt xa za pair vb
    exact ordinal_down_l K (ord.mem xβ) (rank.ordinal.mem rδ) low br
  exact ordinal_down_l K ord rank.ordinal sub rδ

end Rank

section Image
open Model.Forcing.Internal
universe v
variable {N : Structure.{v}} (W : N.Models ZF) (Z : M.Models ZF) (e : N.Domain → M.Domain)
  (ei : Function.Injective e) (ef : ∀ a x, M.mem x (e a) ↔ ∃ b, N.mem b a ∧ e b = x)
local_alias "K" => ZF.modelsKP W
local_alias "K'" => ZF.modelsKP Z
include W Z ei ef

/-- 成员满嵌入把实际下降秩保持到外层，有限读取、节点集和秩下降同时保持。 -/
theorem Ab_rank_d.image_l {ω L P J one B U δ F : N.Domain} (h : Ab_rank_d ω L P J one B U δ F) :
    Ab_rank_d (e ω) (e L) (e P) (e J) (e one) (e B) (e U) (e δ) (e F) := by
  have mem {a b : N.Domain} := image_member_l e ei ef (a := a) (b := b)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) Z.1
  have node (u : N.Domain) : Ab_node0_d ω L P J one B u ↔ Ab_node0_d (e ω) (e L) (e P) (e J) (e one) (e B) (e u) := by
    let ρ : Env N 7 := ⟨fun i => [ω,L,P,J,one,B,u].get i,fun _ => u⟩
    let t (i : Fin 7) := Term.bound i
    exact (ab_node0_sat_l (hE := W.1) ρ (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)).symm.trans
      ((delta0_image_l e ei ef (ab_node0_delta_l ..) ρ).trans
        (ab_node0_sat_l (hE := Z.1) (image_env_l e ρ) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)))
  have step (u v : N.Domain) : Ab_step0_d ω L u v ↔ Ab_step0_d (e ω) (e L) (e u) (e v) := by
    let ρ : Env N 4 := ⟨fun i => [ω,L,u,v].get i,fun _ => u⟩
    exact (ab_step0_sat_l (hE := W.1) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l e ei ef (ab_step0_delta_l ..) ρ).trans
        (ab_step0_sat_l (hE := Z.1) (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  have fn := fn0_of_function_l K' (image_function_l (hEN := Z.1) (hPN := KP.exists_pair K') e ei ef (fn0_function_l K h.function))
  refine ⟨fun u => ⟨?_,?_⟩,image_ord_l W Z e ei ef h.ordinal,fn,?_⟩
  · intro hu
    obtain ⟨v,vU,rfl⟩ := (ef U u).mp hu
    exact (node v).mp ((h.node v).mp vU)
  · rintro ⟨s,sL,t,tL,tag,check⟩
    obtain ⟨s₀,_,rfl⟩ := (ef L s).mp sL
    obtain ⟨t₀,_,rfl⟩ := (ef L t).mp tL
    obtain_dep ⟨v,st⟩ := (kp_pair_l K).total s₀ t₀
    have eq := kpair_unique_l M Z.1 (image_kpair_l e ef st) tag
    have vU := (h.node v).mpr ((node v).mpr ⟨e s₀,sL,e t₀,tL,eq.symm ▸ tag,check⟩)
    exact eq ▸ mem.mpr vU
  · intro u v a b ua vb uv
    obtain ⟨s,_,rfl⟩ := (ef U u).mp (fn.bound_l ua).1
    obtain ⟨t,_,rfl⟩ := (ef U v).mp (fn.bound_l vb).1
    obtain ⟨c,_,rfl⟩ := (ef δ a).mp (fn.bound_l ua).2
    obtain ⟨d,_,rfl⟩ := (ef δ b).mp (fn.bound_l vb).2
    exact mem.mpr (h.decrease s t c d ((entry ..).mpr ua) ((entry ..).mpr vb) ((step s t).mpr uv))

/-- 原模型中的单个可数序数也约束外层新增的全部候选。 -/
theorem ab_outer_bound_l {ω L P J one B : N.Domain} (hw : N.IsOmega ω) (ow : M.IsOmega (e ω))
    (dc : Dc_d (kp_pair_l K) ω) (wf : WellFounded M.mem) (words : Fseq_space_d (kp_pair_l K) ω ω L)
    (prod : N.IsCartesianProduct (kp_pair_l K) P ω ω) (coding : N.IsSetFunctionFromTo (kp_pair_l K) J P ω)
    (forbidden : N.MemberSubset B L)
    (no : ∀ f g, Fn0_d ω ω f → Af_avoid_d B f → Fn0_d ω ω g →
      ¬ (∀ i j a b, N.SuccessorOf j i → Rd_entry_d i b g → Rd_entry_d j a g →
        ∃ k, Ab_address0_d P J a b k ∧ Rd_entry_d k one f)) :
    ∃ δ, N.IsOrdinal δ ∧ N.CardinalLessOrEqual (kp_pair_l K) δ ω ∧
      ∀ f β h, Fn0_d (e ω) (e ω) f → Af_avoid_d (e B) f → M.IsOrdinal β → Fn0_d β (e ω) h →
        (∀ x y a b, M.mem y x → Rd_entry_d y a h → Rd_entry_d x b h →
          ∃ k, Ab_address0_d (e P) (e J) a b k ∧ Rd_entry_d k (e one) f) → M.mem β (e δ) := by
  obtain_dep ⟨U,δ,F,rank,small⟩ := ab_rank_exists_l W hw dc words prod coding forbidden no
  have words' := image_fseq_l W Z e ei ef hw ow words
  have coding' := image_function_l (hEN := Z.1) (hPN := KP.exists_pair K') e ei ef coding
  exact ⟨δ,rank.ordinal,small,fun f β h ff ok ord num order =>
    (rank.image_l W Z e ei ef).bounds_l Z ow wf words' coding' ff ok ord num order⟩

end Image
end YesMetaZFC.SetTheory.Descriptive
