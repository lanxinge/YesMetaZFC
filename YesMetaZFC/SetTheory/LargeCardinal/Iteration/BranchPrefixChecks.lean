import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

section _merged_0_BranchPrefixSchedule
/-! # 同枝上各有限初段的实际共尾代表表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate It_prefix_owner_d / it_prefix_owner_m (B P q S n u) in M using Z.1, I :=
  ⟪∃ i v m s g, kpair0_sat_l(u,i,v) ∧ i ∈ B ∧ n ∈ i ∧ KP.succ0_sat_l(m,n) ∧
    s ∈ S ∧ Formula.satisfies_isRestriction_iff(s,q,m) ∧ rd_entry0_sat_l(i,g,P) ∧ rd_entry0_sat_l(v,s,g)⟫

private set_predicate It_owner_state_d / it_owner_state_m (ω B P q S t) in M using Z, Z.1 :=
  ⟪∃ n u, kpair0_sat_l(t,n,u) ∧ n ∈ ω ∧ it_prefix_owner_sat_l(B,P,q,S,n,u)⟫

private set_predicate It_owner_next_d / it_owner_next_m (t t') in M using Z.1 :=
  ⟪∃ n m u v i j a b, kpair0_sat_l(t,n,u) ∧ kpair0_sat_l(t',m,v) ∧
    kpair0_sat_l(u,i,a) ∧ kpair0_sat_l(v,j,b) ∧ KP.succ0_sat_l(m,n) ∧ i ∈ j⟫

private set_predicate It_owner_index_d / it_owner_index_m (F n) in M using Z.1 :=
  ⟪∀ t, rd_entry0_sat_l(n,t,F) → ∃ u, kpair0_sat_l(t,n,u)⟫

private set_predicate It_owner_lt_d / it_owner_lt_m (u v) in M using Z.1 :=
  ⟪∃ i j a b, kpair0_sat_l(u,i,a) ∧ kpair0_sat_l(v,j,b) ∧ i ∈ j⟫

/-- 第 n 行保存长度 n+1 的原枝初段在更晚阶段的代表。阶段随行严格增加，
    且第 n 行的阶段严格晚于 n，因而所选阶段在原枝上共尾。 -/
structure It_prefix_schedule_d (ω B P q S C L : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I L ω C
  owner : ∀ n u, Rd_entry_d n u L → It_prefix_owner_d Z B P q S n u
  increasing : ∀ n m u v i j a b, M.mem n m → Rd_entry_d n u L → Rd_entry_d m v L →
    KPair_d M u i a → KPair_d M v j b → M.mem i j

/-- 从实际传递锥和外部投影枝构造共尾代表表。依赖选择在实际集合上运行，
    其时钟是同一背景的全部内部自然数。 -/
theorem It_cone_d.prefix_schedule_l (CM : M.Models ZFC) {ω T Q G B d N W P A F S q : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω ω T Q G) (branch : It_branch_d ω T B)
    (cone : It_cone_d I ω B Q G d N W P) (tr : M.TransitiveSet N) (sN : M.mem S N)
    (space : Fseq_space_d I ω A F) (fq : M.IsSetFunctionFromTo I q ω A) (path : Branch_d F S q) :
    ∃ C L, It_prefix_schedule_d Z ω B P q S C L := by
  let ord := diagram.order.ordinal
  have later a b (aw : M.mem a ω) (bw : M.mem b ω) : ∃ i, M.mem i B ∧ M.mem a i ∧ M.mem b i := by
    obtain_dep ⟨j,ha,hb⟩ := branch.front_directed_l Z diagram.order a b aw bw
    obtain_dep ⟨m,succ,mw⟩ := hw.1.2 j (branch.subset j ha.2.1)
    obtain_dep ⟨i,hi,mi⟩ := branch.cofinal m mw
    have ji : M.mem j i := mi.elim (fun e => e ▸ succ.predecessor_mem)
      (fun lt => (ord.mem (branch.subset i hi)).transitive m lt j succ.predecessor_mem)
    have step t (h : t = j ∨ M.mem t j) : M.mem t i :=
      h.elim (fun e => e.symm ▸ ji) (fun lt => (ord.mem (branch.subset i hi)).transitive j ji t lt)
    exact ⟨i,hi,step a ha.2.2,step b hb.2.2⟩
  obtain_dep ⟨D,td,pD⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) P
  obtain_dep ⟨C,prod⟩ := ZF.exists_cartesianProduct Z I B D
  obtain_dep ⟨E,ext⟩ := ZF.exists_cartesianProduct Z I ω C
  have pick n t (nw : M.mem n ω) (tw : M.mem t ω) : ∃ u i v, M.mem u C ∧ KPair_d M u i v ∧ M.mem t i ∧
      It_prefix_owner_d Z B P q S n u := by
    obtain_dep ⟨m,succ,mw⟩ := hw.1.2 n nw
    obtain_dep ⟨s,hs,cut⟩ := (tree_branch_l I Z hw space fq).mp path m mw
    obtain_dep ⟨j,g,a,jg,as⟩ := cone.cover s (tr S sN s hs)
    have jb := (cone.domain j).mpr ⟨g,jg⟩
    obtain_dep ⟨l,lb,nl,tl⟩ := later n t nw tw
    obtain_dep ⟨i,ib,li,ji⟩ := later l j (branch.subset l lb) (branch.subset j jb)
    obtain_dep ⟨h,jh⟩ := diagram.map_l Z (branch.forward_l diagram.order jb ib (.inr ji))
    obtain_dep ⟨g',ig⟩ := (cone.domain i).mp ib
    obtain_dep ⟨v,_,vs⟩ := ((cone.toIt_embedding_d.comp_l Z diagram branch.subset jh jg ig).2 a s).mp as
    have vD := (rd_entry_transitive_l td (rd_entry_transitive_l td pD ig).2 vs).1
    obtain_dep ⟨u,uv⟩ := (I).total i v
    have ni := (ord.mem (branch.subset i ib)).transitive l li n nl
    have ti := (ord.mem (branch.subset i ib)).transitive l li t tl
    exact_pack ⟨u,i,v,(prod u).mpr ⟨i,ib,v,vD,uv⟩,uv,ti,i,v,m,s,g',uv,ib,ni,succ,hs,cut,ig,vs⟩
  let ρ : Env M 5 := ⟨fun k => [ω,B,P,q,S].get k,fun _ => ω⟩
  let φ : UnarySchema 5 := { code := closedₛ it_owner_state_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  have sat t : φ.denote ρ t ↔ It_owner_state_d Z ω B P q S t := readₛ it_owner_state_sat_l Z ..
  obtain_dep ⟨H,split⟩ := ZF.separation_exists_d Z φ ρ E
  have state t : M.mem t H ↔ M.mem t E ∧ It_owner_state_d Z ω B P q S t :=
    (split t).trans (and_congr_right fun _ => sat t)
  let ψ : BinarySchema 0 := { code := closedₛ it_owner_next_m (.bound 1) .newest }
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have next t t' : ψ.denote η t t' ↔ It_owner_next_d t t' := readₛ it_owner_next_sat_l Z ..
  obtain_dep ⟨R,_,rel⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η H
  have total t (ht : M.mem t H) : ∃ t', M.mem t' H ∧ Rd_entry_d t t' R := by
    obtain_dep ⟨n,u,nu,nw,i,a,_,_,_,iu,ib,_,_,_,_,_,_⟩ := ((state t).mp ht).2
    obtain_dep ⟨m,succ,mw⟩ := hw.1.2 n nw
    obtain_dep ⟨v,j,b,vC,jb,ij,owner⟩ := pick m i mw (branch.subset i ib)
    obtain_dep ⟨t',mv⟩ := (I).total m v
    have ht' := (state t').mpr ⟨(ext t').mpr ⟨m,mw,v,vC,mv⟩,m,v,mv,mw,owner⟩
    exact ⟨t',ht',(rel t t').mpr ⟨ht,ht',(next t t').mpr ⟨n,m,u,v,i,j,a,b,nu,mv,iu,jb,succ,ij⟩⟩⟩
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨u,_,_,uC,_,_,uown⟩ := pick o o ow ow
  obtain_dep ⟨t,ot⟩ := (I).total o u
  have tH := (state t).mpr ⟨(ext t).mpr ⟨o,ow,u,uC,ot⟩,o,u,ot,ow,uown⟩
  obtain_dep ⟨L,fL,first,step⟩ := ZFC.dependent_choice_l I CM hw tH total
  let ξ : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  let χ : UnarySchema 1 := { code := closedₛ it_owner_index_m (.bound 1) .newest }
  have read n : χ.denote ξ n ↔ It_owner_index_d L n := readₛ it_owner_index_sat_l Z ..
  have idx : ∀ n, M.mem n ω → It_owner_index_d L n := by
    apply hw.induction (It_owner_index_d L)
    · obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d Z χ ξ ω
      exact ⟨V,fun n => (sep n).trans (and_congr_right fun _ => read n)⟩
    · intro e zero s es
      have eq := Z.1.eq_of_same_members o e (fun x => iff_of_false (empty x) (zero x))
      subst e
      exact ⟨u,(fL.1.2 o t s (first o empty) es) ▸ ot⟩
    · intro n nw ih m succ b mb
      obtain_dep ⟨a,_,na⟩ := fL.2.2 n nw
      obtain_dep ⟨u,nu⟩ := ih a na
      obtain_dep ⟨n',m',u',v,i,j,x,y,nu',mv,_,_,su',_⟩ :=
        (next a b).mp ((rel a b).mp (step n m a b succ na mb)).2.2
      obtain ⟨rfl,_⟩ := kpair_injective_l M nu nu'
      exact ⟨v, (succ.eq Z.1 su').symm ▸ mv⟩
  obtain_dep ⟨_,r,_,fr,coords⟩ := cl_pair_maps_l Z ext
  have fE : M.IsSetFunctionFromTo I L ω E := ⟨fL.1,fL.2.1,fun n hn => by
    obtain_dep ⟨t,ht,nt⟩ := fL.2.2 n hn
    exact ⟨t,((state t).mp ht).1,nt⟩⟩
  obtain_dep ⟨L',fL',rec⟩ := ZF.fseq_compose_l I Z fr fE
  have decode n u (nu : Rd_entry_d n u L') : ∃ t, Rd_entry_d n t L ∧ KPair_d M t n u := by
    obtain_dep ⟨t,nt,tu⟩ := (rec.2 n u).mp nu
    obtain_dep ⟨v,nv⟩ := idx n (fL.input_mem_of_pairMember nt) t nt
    have tv := (coords t n v ((state t).mp (fL.output_mem_of_pairMember nt)).1 nv).2
    exact ⟨t,nt,(fr.1.2 t v u tv tu) ▸ nv⟩
  have owner n u (nu : Rd_entry_d n u L') : It_prefix_owner_d Z B P q S n u := by
    obtain_dep ⟨t,nt,nu'⟩ := decode n u nu
    obtain_dep ⟨m,v,mv,_,own⟩ := ((state t).mp (fL.output_mem_of_pairMember nt)).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M mv nu'
    exact own
  let θ : BinarySchema 0 := { code := closedₛ it_owner_lt_m (.bound 1) .newest }
  have lt u v : θ.denote η u v ↔ It_owner_lt_d u v := readₛ it_owner_lt_sat_l Z ..
  have trans u v w (_ : M.mem u C) (_ : M.mem v C) (hwC : M.mem w C)
      (uv : θ.denote η u v) (vw : θ.denote η v w) : θ.denote η u w := by
    obtain_dep ⟨i,j,a,b,ua,vb,ij⟩ := (lt u v).mp uv
    obtain_dep ⟨j',k,b',c,vb',wc,jk⟩ := (lt v w).mp vw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vb vb'
    obtain_dep ⟨k',kb,c',_,wc'⟩ := (prod w).mp hwC
    have eq := (kpair_injective_l M wc' wc).1
    exact (lt u w).mpr ⟨i,k,a,c,ua,wc,(ord.mem (branch.subset k (eq ▸ kb))).transitive j jk i ij⟩
  have adjacent n m u v (su : M.SuccessorOf m n) (nu : Rd_entry_d n u L') (mv : Rd_entry_d m v L') :
      θ.denote η u v := by
    obtain_dep ⟨a,na,nu'⟩ := decode n u nu
    obtain_dep ⟨b,mb,mv'⟩ := decode m v mv
    obtain_dep ⟨n',m',u',v',i,j,x,y,nu'',mv'',ux,vy,_,ij⟩ :=
      (next a b).mp ((rel a b).mp (step n m a b su na mb)).2.2
    obtain ⟨_,rfl⟩ := kpair_injective_l M nu' nu''
    obtain ⟨_,rfl⟩ := kpair_injective_l M mv' mv''
    exact (lt u v).mpr ⟨i,j,x,y,ux,vy,ij⟩
  refine ⟨C,L',fL',owner,fun n m u v i j a b nm nu mv ua vb => ?_⟩
  obtain_dep ⟨i',j',a',b',ua',vb',ij⟩ := (lt u v).mp (ZF.rel_chain_l I Z θ η hw fL' trans adjacent n m u v nm nu mv)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua ua'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vb vb'
  exact ij

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_BranchPrefixSchedule

section _merged_1_BranchPrefixChecks
/-! # 共尾代表表的有限树节点检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate It_prefix_digit_d / it_prefix_digit_m (s i a) in M using Z.1 :=
  ⟪∃ p ∈ s, ∃ r ∈ p, ∃ v ∈ r,
    kpair0_sat_l(p,i,v) ∧ (∃ t ∈ v, ∃ b ∈ t, kpair0_sat_l(v,a,b))⟫

theorem it_prefix_digit_delta_l {n} (s i a : Term n) : (it_prefix_digit_m s i a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))))

theorem it_prefix_digit_iff_l {s i a : M.Domain} :
    It_prefix_digit_d s i a ↔ ∃ v b, Rd_entry_d i v s ∧ KPair_d M v a b := by
  refine ⟨fun ⟨p,hp,r,_,v,_,iv,t,_,b,_,code⟩ => ⟨v,b,⟨p,iv,hp⟩,code⟩,?_⟩
  rintro ⟨v,b,⟨p,iv,hp⟩,code⟩
  obtain_dep ⟨r,hr,vr⟩ := (kpair_union_l M iv v).mpr (.inr rfl)
  obtain_dep ⟨t,ht,bt⟩ := (kpair_union_l M code b).mpr (.inr rfl)
  exact_pack ⟨p,hp,r,hr,v,vr,iv,t,ht,b,bt,code⟩

/-- 有限节点只检查所属阶段、原树成员、长度及实数坐标。 -/
noncomputable def It_prefix_test_d (ω o Q G B A₀ S₀ x n u : M.Domain) : Prop :=
    ∃ i v m a X R w z k Aᵢ Sᵢ j, KPair_d M u i v ∧ M.mem i B ∧ M.mem n i ∧ M.SuccessorOf m n ∧
      Rd_entry_d i a Q ∧ Smdl_d I a X R ∧ Rr_layer_d I ω X R w z ∧ Rd_entry_d m k z ∧
      It_map_d G o i j ∧ Rd_entry_d A₀ Aᵢ j ∧ Rd_entry_d S₀ Sᵢ j ∧ Rd_entry_d v Sᵢ R ∧
      Rr_truth_d I X R (fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (fun l => [k,Aᵢ,v].get l) ∧
      ∀ l a l' a', M.mem l m → Rd_entry_d l a x → Rd_entry_d l l' z → Rd_entry_d a a' z →
        Rr_truth_d I X R (it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (fun p => [v,l',a'].get p)

/-- 一行的树成员、长度和实数坐标，由有限节点的原关系解释读取。 -/
theorem It_prefix_schedule_d.row_truth_l {ω o c T Q G E B d N W P C L q A S A₀ S₀ e x n u : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (fq : M.IsSetFunctionFromTo I q ω A) (proj : M.IsLeftFunctionProjection I x q ω ω)
    (table : It_prefix_schedule_d Z ω B P q S C L) (row : Rd_entry_d n u L) :
    It_prefix_test_d Z ω o Q G B A₀ S₀ x n u := by
  let hw := tree.omega
  obtain_dep ⟨i,v,m,s,g,uv,ib,ni,su,hs,rs,ig,vs⟩ := table.owner n u row
  obtain_dep ⟨a,ha⟩ := (tree.diagram.model_domain i).mp (branch.subset i ib)
  obtain_dep ⟨X,R,w,K,z,src,core,numbers⟩ := (tree.sources i a ha).objects
  have leg := cone.elementary i g a X R ig ha src
  have num := numbers.omega_image_mem_l I Z hw core.ext src dst tr leg
  obtain_dep ⟨j,hj⟩ := tree.diagram.map_l Z (tree.diagram.order.root_l Z empty i (branch.subset i ib))
  have cmp := cone.toIt_embedding_d.comp_l Z tree.diagram branch.subset hj root ig
  obtain_dep ⟨Aᵢ,jA,gA⟩ := (cmp.2 A₀ A).mp ea
  obtain_dep ⟨Sᵢ,jS,gS⟩ := (cmp.2 S₀ S).mp es
  have mw : M.mem m ω := by
    obtain_dep ⟨k,hk,kw⟩ := hw.1.2 n (table.function.input_mem_of_pairMember row)
    exact (hk.eq Z.1 su) ▸ kw
  obtain_dep ⟨k,_,mk⟩ := numbers.injection.1.2.2 m mw
  have mem := (leg.relation_l I Z hw src dst.1 vs gS).mpr
    ((dst.2 s S).mpr ⟨leg.1.1.output_mem_of_pairMember vs,leg.1.1.output_mem_of_pairMember gS,hs⟩)
  refine_pack ⟨i,v,m,a,X,R,w,z,k,Aᵢ,Sᵢ,j,uv,ib,ni,su,ha,src,numbers,mk,hj,jA,jS,mem,?_,?_⟩
  · let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    have before : Fn0_d m A s := fn0_of_function_l (ZF.modelsKP Z) (rs.isSetFunctionFromTo fq
      (hw.transitive (ZF.modelsKP Z) m mw))
    have good := (rr_truth_mem_l I tr dst φ (fn0_delta_l ..) (fun l => [m,A,s].get l)).mpr
      ⟨Fin.cases (leg.1.1.output_mem_of_pairMember (num.2 m k mk)) (Fin.cases
        (leg.1.1.output_mem_of_pairMember gA) (Fin.cases (leg.1.1.output_mem_of_pairMember vs) (fun i => Fin.elim0 i))),
        (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr before⟩
    exact good.pull_l I Z hw src dst.1 leg (fn0_m_freeClosed _ _ _ rfl rfl rfl)
      (Fin.cases (num.2 m k mk) (Fin.cases gA (Fin.cases vs (fun i => Fin.elim0 i))))
  · intro l a l' a' lm la ll aa
    let φ := it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    obtain_dep ⟨y,b,ly,ab⟩ := (proj.2 l a).mp la
    have before := (it_prefix_digit_iff_l (s := s) (i := l) (a := a)).mpr ⟨y,b,(rs.2 l y).mpr ⟨lm,ly⟩,ab⟩
    have xl := num.2 l l' ll
    have xa := num.2 a a' aa
    have good := (rr_truth_mem_l I tr dst φ (it_prefix_digit_delta_l ..) (fun p => [s,l,a].get p)).mpr
      ⟨Fin.cases (leg.1.1.output_mem_of_pairMember vs) (Fin.cases
        (leg.1.1.output_mem_of_pairMember xl) (Fin.cases (leg.1.1.output_mem_of_pairMember xa) (fun i => Fin.elim0 i))),
        (it_prefix_digit_sat_l Z _ (.bound 0) (.bound 1) (.bound 2)).mpr before⟩
    exact good.pull_l I Z hw src dst.1 leg (it_prefix_digit_m_freeClosed _ _ _ rfl rfl rfl)
      (Fin.cases vs (Fin.cases xl (Fin.cases xa (fun i => Fin.elim0 i))))

noncomputable def It_prefix_link_d (Q G u v : M.Domain) : Prop :=
    ∃ i j a b f t c X R, KPair_d M u i a ∧ KPair_d M v j b ∧ M.mem i j ∧
      It_map_d G i j f ∧ Rd_entry_d a t f ∧ Rd_entry_d j c Q ∧ Smdl_d I c X R ∧
      Rr_truth_d I X R (Formula.subset (.bound 0 : Term 2) (.bound 1)) (fun k => [t,b].get k)

/-- 两行按原树的实际边比较。较早代表的像在较晚模型中是较晚代表的初段。 -/
theorem It_prefix_schedule_d.compatible_l {ω T Q G B d N W P C L q A S n m u v : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω ω T Q G) (branch : It_branch_d ω T B)
    (cone : It_cone_d I ω B Q G d N W P) (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (fq : M.IsSetFunctionFromTo I q ω A) (table : It_prefix_schedule_d Z ω B P q S C L)
    (nm : M.mem n m) (nu : Rd_entry_d n u L) (mv : Rd_entry_d m v L) : It_prefix_link_d Z Q G u v := by
  obtain_dep ⟨i,a,k,s,g,ua,ib,_,su,_,rs,ig,as⟩ := table.owner n u nu
  obtain_dep ⟨j,b,l,s',g',vb,jb,_,sv,_,rt,jg,bt⟩ := table.owner m v mv
  have ij := table.increasing n m u v i j a b nm nu mv ua vb
  obtain_dep ⟨f,hf⟩ := diagram.map_l Z (branch.forward_l diagram.order ib jb (.inr ij))
  obtain_dep ⟨t,at',ts⟩ := ((cone.toIt_embedding_d.comp_l Z diagram branch.subset hf ig jg).2 a s).mp as
  obtain_dep ⟨c,X,R,jc,mdl⟩ := diagram.model_l Z (branch.subset j jb)
  have leg := cone.elementary j g' c X R jg jc mdl
  have wn := table.function.input_mem_of_pairMember nu
  have wm := table.function.input_mem_of_pairMember mv
  have wk : M.mem k ω := by
    obtain_dep ⟨k',hk,hkw⟩ := hw.1.2 n wn
    exact hk.eq Z.1 su ▸ hkw
  have kl : M.MemberSubset k l := fun h hh => (sv h).mpr (.inl (((su h).mp hh).elim
    (fun hn => (diagram.order.ordinal.mem wm).transitive n nm h hn)
    (fun he => Z.1.eq_of_same_members h n he ▸ nm)))
  have sub : M.MemberSubset s s' := by
    intro p hp
    have fs := rs.isSetFunctionFromTo fq (hw.transitive (ZF.modelsKP Z) k wk)
    obtain_dep ⟨h,w,pair⟩ := fs.1.1 p hp
    obtain_dep ⟨hk,hq⟩ := (rs.2 h w).mp ⟨p,pair,hp⟩
    obtain_dep ⟨p',pair',hp'⟩ := (rt.2 h w).mpr ⟨kl h hk,hq⟩
    exact kpair_unique_l M Z.1 pair' pair ▸ hp'
  let φ := Formula.subset (.bound 0 : Term 2) (.bound 1)
  have truth := (rr_truth_mem_l I tr dst φ (.atom _ _ _) (fun k => [s,s'].get k)).mpr
    ⟨Fin.cases (leg.1.1.output_mem_of_pairMember ts) (Fin.cases (leg.1.1.output_mem_of_pairMember bt)
      (fun i => Fin.elim0 i)),(Formula.satisfies_subset_iff ..).mpr sub⟩
  exact_pack ⟨i,j,a,b,f,t,c,X,R,ua,vb,ij,hf,at',jc,mdl,
    truth.pull_l I Z hw mdl dst.1 leg (by simp -implicitDefEqProofs [φ])
      (Fin.cases ts (Fin.cases bt (fun i => Fin.elim0 i)))⟩

/-- 共尾标记及当前模型代表的完整有限检验。 -/
structure It_prefix_tests_d (ω o Q G B A₀ S₀ x C L : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I L ω C
  row : ∀ n u, Rd_entry_d n u L → It_prefix_test_d Z ω o Q G B A₀ S₀ x n u
  link : ∀ n m u v, M.mem n m → Rd_entry_d n u L → Rd_entry_d m v L → It_prefix_link_d Z Q G u v

/-- 投影枝产生同一共尾枝上可用原阶段模型逐行检验的实际代表序列。 -/
theorem Tp_projection_d.prefix_tests_l (CM : M.Models ZFC) {ω o c T Q G E B d N W P A F S A₀ S₀ e x : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (space : Fseq_space_d I ω A F) (proj : Tp_projection_d I ω ω A F S x) :
    ∃ C L, It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L := by
  obtain_dep ⟨q,fq,path,coord⟩ := proj
  have oc := tree.root o empty
  obtain_dep ⟨X,R,_,_,_,mdl,_,_⟩ := (tree.sources o c oc).objects
  have sN := (cone.elementary o e c X R root oc mdl).1.1.output_mem_of_pairMember es
  obtain_dep ⟨C,L,tab⟩ := cone.prefix_schedule_l Z CM tree.omega tree.diagram branch tr sN space fq path
  exact ⟨C,L,tab.function,fun _ _ => tab.row_truth_l Z tree empty branch cone dst tr root ea es fq coord,
    fun _ _ _ _ => tab.compatible_l Z tree.omega tree.diagram branch cone dst tr fq⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_BranchPrefixChecks
