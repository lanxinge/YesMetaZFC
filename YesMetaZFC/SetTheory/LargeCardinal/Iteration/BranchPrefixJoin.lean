import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixChecks
import YesMetaZFC.Tactic.Witness.Let

/-! # 通过有限检验的代表表还原外部投影枝 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_prefix_value_d / it_prefix_value_m (P L n s) in M using Z.1 :=
  ⟪∃ u i v g, rd_entry0_sat_l(n,u,L) ∧ kpair0_sat_l(u,i,v) ∧ rd_entry0_sat_l(i,g,P) ∧ rd_entry0_sat_l(v,s,g)⟫

/-- 有限检验在原锥中给出实际树节点，长度和所有实数位仍精确。 -/
theoremₛ It_prefix_test_d.image_l {ω o c T Q G E B d N W P e A₀ S₀ A S x n u}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (nw : M.mem n ω) (fx : Fn0_d ω ω x) (test : It_prefix_test_d Z ω o Q G B A₀ S₀ x n u) :
    ∃ i v g s m, KPair_d M u i v ∧ Rd_entry_d i g P ∧ Rd_entry_d v s g ∧ M.mem s S ∧
      M.SuccessorOf m n ∧ M.IsSetFunctionFromTo I s m A ∧
      ∀ l a, M.mem l m → Rd_entry_d l a x → It_prefix_digit_d s l a := by
  let hw := tree.omega
  obtain_dep ⟨i,v,m,a,X,R,w,z,k,Aᵢ,Sᵢ,j,uv,ib,_,su,ia,mdl,numbers,mk,hj,jA,jS,vs,fn,digit⟩ := test
  obtain_dep ⟨X',R',_,_,_,mdl',core,_⟩ := (tree.sources i a ia).objects
  obtain_dep ⟨eqX,eqR⟩ := smdl_unique_l I mdl' mdl
  subst X' R'
  obtain_dep ⟨g,ig⟩ := (cone.domain i).mp ib
  haveₛ leg := cone.elementary .. ig ia mdl
  have oc := tree.root o empty
  obtain_dep ⟨Y,U,_,_,_,src,_,_⟩ := (tree.sources o c oc).objects
  haveₛ lead := tree.diagram.elementary via []
  have cmp := cone.toIt_embedding_d.comp_l Z tree.diagram branch.subset hj root ig
  obtain_dep ⟨A',jA',gA'⟩ := (cmp.2 A₀ A).mp ea
  obtain_dep ⟨S',jS',gS'⟩ := (cmp.2 S₀ S).mp es
  have gA := lead.1.1.1.2 A₀ A' Aᵢ jA' jA ▸ gA'
  have gS := lead.1.1.1.2 S₀ S' Sᵢ jS' jS ▸ gS'
  haveₛ num := numbers.omega_image_mem_l via [core.ext]
  chaseₛ [leg.1, (fn.1 2)] at v as ⟨s,hs,gs⟩
  have mem := ((dst.2 s S).mp ((leg.relation_l I Z hw mdl dst.1 gs gS).mp vs)).2.2
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have img : Rr_truth_d I N W φ (fun l => [m,A,s].get l) :=
    fn.map_l I Z hw mdl dst.1 leg (fn0_m_freeClosed _ _ _ rfl rfl rfl) (by rowₛ)
  have ff := (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mp
    ((rr_truth_mem_l I tr dst φ (fn0_delta_l ..) (fun l => [m,A,s].get l)).mp img).2
  refine_pack ⟨i,v,g,s,m,uv,ig,gs,mem,su,fn0_function_l (ZF.modelsKP Z) ff,?_⟩
  intro l a lm la
  have mw : M.mem m ω := by
    obtain_dep ⟨m',h,mw⟩ := hw.1.2 n nw
    exact h.eq Z.1 su ▸ mw
  have lw := hw.transitive (ZF.modelsKP Z) m mw l lm
  chaseₛ [numbers.injection] at l as ⟨l',_,ll⟩
  chaseₛ [numbers.injection] at a as ⟨a',_,aa⟩
  let ψ := it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have img : Rr_truth_d I N W ψ (fun p => [s,l,a].get p) :=
    (digit l a l' a' lm la ll aa).map_l I Z hw mdl dst.1 leg (it_prefix_digit_m_freeClosed _ _ _ rfl rfl rfl)
    (by rowₛ)
  exact (it_prefix_digit_sat_l Z _ (.bound 0) (.bound 1) (.bound 2)).mp
    ((rr_truth_mem_l I tr dst ψ (it_prefix_digit_delta_l ..) (fun p => [s,l,a].get p)).mp img).2

/-- 全部有限检验在实际锥内合成一个投影枝。取并在背景中进行。 -/
theoremₛ It_prefix_tests_d.projection_l {ω o c T Q G E B d N W P e A₀ S₀ A F S x C L}
    (tree empty branch cone dst tr root ea es)
    (space : Fseq_space_d I ω A F) (treeS : Tree_d F S) (fx)
    (tests : It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L) : Tp_projection_d I ω ω A F S x := by
  let hw := tree.omega
  let K := ZF.modelsKP Z
  have unique {n s t} (hs : It_prefix_value_d P L n s) (ht : It_prefix_value_d P L n t) : s = t := by
    obtain_dep ⟨u,i,v,g,nu,uv,ig,vs⟩ := hs
    obtain_dep ⟨u',i',v',g',nu',uv',ig',vt⟩ := ht
    have eq := tests.function.1.2 n u u' nu nu'
    subst u'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv uv'
    have eq := cone.function.2 i g g' ig ig'
    subst g'
    obtain_dep ⟨c,X,R,ic,mdl⟩ := tree.diagram.model_l Z (branch.subset i ((cone.domain i).mpr ⟨g,ig⟩))
    exact (fillₛ cone.elementary via []).1.1.1.2 v s t vs vt
  have read n (nw : M.mem n ω) : ∃ s m, It_prefix_value_d P L n s ∧ M.mem s S ∧
      M.SuccessorOf m n ∧ M.IsSetFunctionFromTo I s m A ∧
      ∀ l a, M.mem l m → Rd_entry_d l a x → It_prefix_digit_d s l a := by
    chaseₛ [tests.function] at n as ⟨u,_,nu⟩
    balance via [(tests.row n u nu).image_l Z tree empty branch cone dst tr root ea es nw fx]
  letₛ J := ⟪n ∈ ω ↦ s ∈ S | It_prefix_value_d(P, L, n, s)⟫ using I with fn, entries
  · balance via []
  · intro n s nw hs
    obtain_dep ⟨s',_,s'J,s'S,_⟩ := read n nw
    balance [unique]
  have decode n s (ns : Rd_entry_d n s J) : It_prefix_value_d P L n s := ((entries n s).mp ns).2
  have shape {n s} (ns : Rd_entry_d n s J) : ∃ m, M.SuccessorOf m n ∧ M.IsSetFunctionFromTo I s m A ∧
      ∀ l a, M.mem l m → Rd_entry_d l a x → It_prefix_digit_d s l a := by
    obtain_dep ⟨s',m,hs,_,hm,fs,digits⟩ := read n (fn.input_mem_of_pairMember ns)
    exact unique hs (decode n s ns) ▸ ⟨m,hm,fs,digits⟩
  have align {n m s t} (nm : M.mem n m) (ns : Rd_entry_d n s J) (mt : Rd_entry_d m t J) : M.MemberSubset s t := by
    obtain_dep ⟨u,i,a,g,nu,ua,ig,as⟩ := decode n s ns
    obtain_dep ⟨v,j,b,h,mv,vb,jh,bt⟩ := decode m t mt
    obtain_dep ⟨i',j',a',b',f,z,c,X,R,ua',vb',_,ijf,az,jc,mdl,sub⟩ := tests.link n m u v nm nu mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua ua'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vb vb'
    haveₛ leg := cone.elementary via []
    chaseₛ [leg.1, (sub.1 0)] at z as ⟨s',_,zs⟩
    haveₛ back := cone.commute .. ijf ig jh a z s' az zs
    obtain_dep ⟨c',X',R',ic,m₀⟩ := tree.diagram.model_l Z (branch.subset i ((cone.domain i).mpr ⟨g,ig⟩))
    have eq := (fillₛ cone.elementary via [m₀]).1.1.1.2 a s' s back as
    have im : Rr_truth_d I N W (Formula.subset (.bound 0 : Term 2) (.bound 1)) (fun k => [s,t].get k) :=
      sub.map_l I Z hw mdl dst.1 leg ((Formula.subset_freeClosed_iff ..).mpr ⟨rfl, rfl⟩) (by rowₛ [eq ▸ zs])
    exact (Formula.satisfies_subset_iff ..).mp ((rr_truth_mem_l I tr dst
      (Formula.subset (.bound 0 : Term 2) (.bound 1)) (.atom _ _ _) (fun k => [s,t].get k)).mp im).2
  letₛ q := ⟪⋃(ranₛ(J) as D)⟫ with un
  have value i a : Rd_entry_d i a q ↔ ∃ n s, Rd_entry_d n s J ∧ Rd_entry_d i a s := by
    constructor
    · rintro ⟨p,ip,hp⟩
      obtain_dep ⟨s,hs,sp⟩ := (un p).mp hp
      exact ((hD s).mp hs).elim fun n ns => ⟨n,s,ns,p,ip,sp⟩
    · rintro ⟨n,s,ns,p,ip,sp⟩
      exact ⟨p,ip,(un p).mpr ⟨s,(hD s).mpr ⟨n,ns⟩,sp⟩⟩
  have lift {i a n s} (ns : Rd_entry_d n s J) (ia : Rd_entry_d i a s) : Rd_entry_d i a q :=
    (value i a).mpr ⟨n,s,ns,ia⟩
  have bound {i a} (ia : Rd_entry_d i a q) : M.mem i ω ∧ M.mem a A := by
    obtain_dep ⟨n,s,ns,ia⟩ := (value i a).mp ia
    obtain_dep ⟨m,su,fs,_⟩ := shape ns
    obtain_dep ⟨m',h,mw⟩ := hw.1.2 n (fn.input_mem_of_pairMember ns)
    exact ⟨hw.transitive K m (h.eq Z.1 su ▸ mw) i (by chaseₛ),by chaseₛ⟩
  have fq : M.IsSetFunctionFromTo I q ω A := by
    refine ⟨⟨?_,?_⟩,?_ ,?_⟩
    · intro p hp
      obtain_dep ⟨s,hs,sp⟩ := (un p).mp hp
      balance via [(hD s).mp hs]
    · intro i a b ia ib
      obtain_dep ⟨n,s,ns,sa⟩ := (value i a).mp ia
      obtain_dep ⟨m,t,mt,tb⟩ := (value i b).mp ib
      obtain_dep ⟨_,_,fs,_⟩ := shape ns
      obtain_dep ⟨_,_,ft,_⟩ := shape mt
      have push {p w v} (sub : M.MemberSubset w v) (h : Rd_entry_d i p w) : Rd_entry_d i p v :=
        h.elim fun r ⟨c,hr⟩ => ⟨r,c,sub r hr⟩
      rcases tree.diagram.order.ordinal.wellOrder.linear.compare n (fn.input_mem_of_pairMember ns)
        m (fn.input_mem_of_pairMember mt) with eq | nm | mn
      · have eq₀ := Z.1.eq_of_same_members n m eq
        balance via [fs.1, fn.1]
      · exact ft.1.2 i a b (push (align nm ns mt) sa) tb
      · exact fs.1.2 i a b sa (push (align mn mt ns) tb)
    · intro i
      refine ⟨fun iw => ?_,fun ⟨a,ia⟩ => (bound ia).1⟩
      chaseₛ [fn] at i as ⟨s,_,is⟩
      obtain_dep ⟨_,su,fs,_⟩ := shape is
      chaseₛ [fs, su.predecessor_mem] at i as ⟨a,_,ia⟩
      balance via []
    · intro i iw
      chaseₛ [fn] at i as ⟨s,_,is⟩
      obtain_dep ⟨_,su,fs,_⟩ := shape is
      chaseₛ [fs, su.predecessor_mem] at i as ⟨a,ha,ia⟩
      balance via []
  refine ⟨q,fq,?_,fn0_function_l K fx,?_⟩
  · intro s hs sq
    obtain_dep ⟨n,nw,fs⟩ := (space s).mp hs
    chaseₛ [fn] at n as ⟨t,ht,nt⟩
    obtain_dep ⟨_,su,ft,_⟩ := shape nt
    refine treeS.2 t ht s hs (fun p hp => ?_)
    obtain_dep ⟨i,a,ia⟩ := fs.1.1 p hp
    chaseₛ [ft, ((su i).mpr (.inl (fs.input_mem_of_pairMember ⟨p,ia,hp⟩)))] at i as ⟨b,_,ib⟩
    have eq := fq.1.2 i a b ⟨p,ia,sq p hp⟩ (lift nt ib)
    obtain_dep ⟨p',ip',hp'⟩ := eq.symm ▸ ib
    exact kpair_unique_l M Z.1 ip' ia ▸ hp'
  · intro i a
    have push {a} (ia : Rd_entry_d i a x) : ∃ v b, Rd_entry_d i v q ∧ KPair_d M v a b := by
      chaseₛ [fn] at i as ⟨s,_,is⟩
      obtain_dep ⟨_,su,_,digits⟩ := shape is
      obtain_dep ⟨v,b,iv,ab⟩ := (it_prefix_digit_iff_l).mp (digits i a su.predecessor_mem ia)
      exact ⟨v,b,lift is iv,ab⟩
    refine ⟨push,?_⟩
    rintro ⟨v,b,iv,pair⟩
    chaseₛ [fx] at i as ⟨a',_,ia'⟩
    obtain_dep ⟨v',b',iv',pair'⟩ := push ia'
    have eq := fq.1.2 i v' v iv' iv
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'

end YesMetaZFC.SetTheory.LargeCardinal
