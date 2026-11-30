import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters

/-! # 同枝上各有限初段的实际共尾代表表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
    obtain ⟨j,ha,hb⟩ := branch.front_directed_l Z diagram.order a b aw bw
    obtain ⟨m,succ,mw⟩ := hw.1.2 j (branch.subset j ha.2.1)
    obtain ⟨i,hi,mi⟩ := branch.cofinal m mw
    have ji : M.mem j i := mi.elim (fun e => e ▸ succ.predecessor_mem)
      (fun lt => (ord.mem (branch.subset i hi)).transitive m lt j succ.predecessor_mem)
    have step t (h : t = j ∨ M.mem t j) : M.mem t i :=
      h.elim (fun e => e.symm ▸ ji) (fun lt => (ord.mem (branch.subset i hi)).transitive j ji t lt)
    exact ⟨i,hi,step a ha.2.2,step b hb.2.2⟩
  obtain ⟨D,td,pD⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) P
  obtain ⟨C,prod⟩ := ZF.exists_cartesianProduct Z I B D
  obtain ⟨E,ext⟩ := ZF.exists_cartesianProduct Z I ω C
  have pick n t (nw : M.mem n ω) (tw : M.mem t ω) : ∃ u i v, M.mem u C ∧ KPair_d M u i v ∧ M.mem t i ∧
      It_prefix_owner_d Z B P q S n u := by
    obtain ⟨m,succ,mw⟩ := hw.1.2 n nw
    obtain ⟨s,hs,cut⟩ := (tree_branch_l I Z hw space fq).mp path m mw
    obtain ⟨j,g,a,jg,as⟩ := cone.cover s (tr S sN s hs)
    have jb := (cone.domain j).mpr ⟨g,jg⟩
    obtain ⟨l,lb,nl,tl⟩ := later n t nw tw
    obtain ⟨i,ib,li,ji⟩ := later l j (branch.subset l lb) (branch.subset j jb)
    obtain ⟨h,jh⟩ := diagram.map_l Z (branch.forward_l diagram.order jb ib (.inr ji))
    obtain ⟨g',ig⟩ := (cone.domain i).mp ib
    obtain ⟨v,_,vs⟩ := ((cone.toIt_embedding_d.comp_l Z diagram branch.subset jh jg ig).2 a s).mp as
    have vD := (rd_entry_transitive_l td (rd_entry_transitive_l td pD ig).2 vs).1
    obtain ⟨u,uv⟩ := (I).total i v
    have ni := (ord.mem (branch.subset i ib)).transitive l li n nl
    have ti := (ord.mem (branch.subset i ib)).transitive l li t tl
    exact ⟨u,i,v,(prod u).mpr ⟨i,ib,v,vD,uv⟩,uv,ti,i,v,m,s,g',uv,ib,ni,succ,hs,cut,ig,vs⟩
  let ρ : Env M 5 := ⟨fun k => [ω,B,P,q,S].get k,fun _ => ω⟩
  let φ : UnarySchema 5 := { code := closedₛ it_owner_state_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  have sat t : φ.denote ρ t ↔ It_owner_state_d Z ω B P q S t := readₛ it_owner_state_sat_l Z ..
  obtain ⟨H,split⟩ := ZF.separation_exists_d Z φ ρ E
  have state t : M.mem t H ↔ M.mem t E ∧ It_owner_state_d Z ω B P q S t :=
    (split t).trans (and_congr_right fun _ => sat t)
  let ψ : BinarySchema 0 := { code := closedₛ it_owner_next_m (.bound 1) .newest }
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have next t t' : ψ.denote η t t' ↔ It_owner_next_d t t' := readₛ it_owner_next_sat_l Z ..
  obtain ⟨R,_,rel⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η H
  have total t (ht : M.mem t H) : ∃ t', M.mem t' H ∧ Rd_entry_d t t' R := by
    obtain ⟨n,u,nu,nw,i,a,_,_,_,iu,ib,_,_,_,_,_,_⟩ := ((state t).mp ht).2
    obtain ⟨m,succ,mw⟩ := hw.1.2 n nw
    obtain ⟨v,j,b,vC,jb,ij,owner⟩ := pick m i mw (branch.subset i ib)
    obtain ⟨t',mv⟩ := (I).total m v
    have ht' := (state t').mpr ⟨(ext t').mpr ⟨m,mw,v,vC,mv⟩,m,v,mv,mw,owner⟩
    exact ⟨t',ht',(rel t t').mpr ⟨ht,ht',(next t t').mpr ⟨n,m,u,v,i,j,a,b,nu,mv,iu,jb,succ,ij⟩⟩⟩
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨u,_,_,uC,_,_,uown⟩ := pick o o ow ow
  obtain ⟨t,ot⟩ := (I).total o u
  have tH := (state t).mpr ⟨(ext t).mpr ⟨o,ow,u,uC,ot⟩,o,u,ot,ow,uown⟩
  obtain ⟨L,fL,first,step⟩ := ZFC.dependent_choice_l I CM hw tH total
  let ξ : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  let χ : UnarySchema 1 := { code := closedₛ it_owner_index_m (.bound 1) .newest }
  have read n : χ.denote ξ n ↔ It_owner_index_d L n := readₛ it_owner_index_sat_l Z ..
  have idx : ∀ n, M.mem n ω → It_owner_index_d L n := by
    apply hw.induction (It_owner_index_d L)
    · obtain ⟨V,sep⟩ := ZF.separation_exists_d Z χ ξ ω
      exact ⟨V,fun n => (sep n).trans (and_congr_right fun _ => read n)⟩
    · intro e zero s es
      have eq := Z.1.eq_of_same_members o e (fun x => iff_of_false (empty x) (zero x))
      subst e
      exact ⟨u,(fL.1.2 o t s (first o empty) es) ▸ ot⟩
    · intro n nw ih m succ b mb
      obtain ⟨a,_,na⟩ := fL.2.2 n nw
      obtain ⟨u,nu⟩ := ih a na
      obtain ⟨n',m',u',v,i,j,x,y,nu',mv,_,_,su',_⟩ :=
        (next a b).mp ((rel a b).mp (step n m a b succ na mb)).2.2
      obtain ⟨rfl,_⟩ := kpair_injective_l M nu nu'
      exact ⟨v, (succ.eq Z.1 su').symm ▸ mv⟩
  obtain ⟨_,r,_,fr,coords⟩ := cl_pair_maps_l Z ext
  have fE : M.IsSetFunctionFromTo I L ω E := ⟨fL.1,fL.2.1,fun n hn => by
    obtain ⟨t,ht,nt⟩ := fL.2.2 n hn
    exact ⟨t,((state t).mp ht).1,nt⟩⟩
  obtain ⟨L',fL',rec⟩ := ZF.fseq_compose_l I Z fr fE
  have decode n u (nu : Rd_entry_d n u L') : ∃ t, Rd_entry_d n t L ∧ KPair_d M t n u := by
    obtain ⟨t,nt,tu⟩ := (rec.2 n u).mp nu
    obtain ⟨v,nv⟩ := idx n (fL.input_mem_of_pairMember nt) t nt
    have tv := (coords t n v ((state t).mp (fL.output_mem_of_pairMember nt)).1 nv).2
    exact ⟨t,nt,(fr.1.2 t v u tv tu) ▸ nv⟩
  have owner n u (nu : Rd_entry_d n u L') : It_prefix_owner_d Z B P q S n u := by
    obtain ⟨t,nt,nu'⟩ := decode n u nu
    obtain ⟨m,v,mv,_,own⟩ := ((state t).mp (fL.output_mem_of_pairMember nt)).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M mv nu'
    exact own
  let θ : BinarySchema 0 := { code := closedₛ it_owner_lt_m (.bound 1) .newest }
  have lt u v : θ.denote η u v ↔ It_owner_lt_d u v := readₛ it_owner_lt_sat_l Z ..
  have trans u v w (_ : M.mem u C) (_ : M.mem v C) (hwC : M.mem w C)
      (uv : θ.denote η u v) (vw : θ.denote η v w) : θ.denote η u w := by
    obtain ⟨i,j,a,b,ua,vb,ij⟩ := (lt u v).mp uv
    obtain ⟨j',k,b',c,vb',wc,jk⟩ := (lt v w).mp vw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vb vb'
    obtain ⟨k',kb,c',_,wc'⟩ := (prod w).mp hwC
    have eq := (kpair_injective_l M wc' wc).1
    exact (lt u w).mpr ⟨i,k,a,c,ua,wc,(ord.mem (branch.subset k (eq ▸ kb))).transitive j jk i ij⟩
  have adjacent n m u v (su : M.SuccessorOf m n) (nu : Rd_entry_d n u L') (mv : Rd_entry_d m v L') :
      θ.denote η u v := by
    obtain ⟨a,na,nu'⟩ := decode n u nu
    obtain ⟨b,mb,mv'⟩ := decode m v mv
    obtain ⟨n',m',u',v',i,j,x,y,nu'',mv'',ux,vy,_,ij⟩ :=
      (next a b).mp ((rel a b).mp (step n m a b su na mb)).2.2
    obtain ⟨_,rfl⟩ := kpair_injective_l M nu' nu''
    obtain ⟨_,rfl⟩ := kpair_injective_l M mv' mv''
    exact (lt u v).mpr ⟨i,j,x,y,ux,vy,ij⟩
  refine ⟨C,L',fL',owner,fun n m u v i j a b nm nu mv ua vb => ?_⟩
  obtain ⟨i',j',a',b',ua',vb',ij⟩ := (lt u v).mp (ZF.rel_chain_l I Z θ η hw fL' trans adjacent n m u v nm nu mv)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua ua'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vb vb'
  exact ij

end YesMetaZFC.SetTheory.LargeCardinal
