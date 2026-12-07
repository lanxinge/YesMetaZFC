import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixChecks

/-! # 通过有限检验的代表表还原外部投影枝 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_prefix_value_d / it_prefix_value_m (P L n s) in M using Z.1 :=
  ⟪∃ u i v g, rd_entry0_sat_l(n,u,L) ∧ kpair0_sat_l(u,i,v) ∧ rd_entry0_sat_l(i,g,P) ∧ rd_entry0_sat_l(v,s,g)⟫

/-- 有限检验在原锥中给出实际树节点，长度和所有实数位仍精确。 -/
theorem It_prefix_test_d.image_l {ω o c T Q G E B d N W P e A₀ S₀ A S x n u : M.Domain}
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
  have leg := cone.elementary i g a X R ig ia mdl
  have oc := tree.root o empty
  obtain_dep ⟨Y,U,_,_,_,src,_,_⟩ := (tree.sources o c oc).objects
  have lead := tree.diagram.elementary o i j c Y U a X R hj oc ia src mdl
  have cmp := cone.toIt_embedding_d.comp_l Z tree.diagram branch.subset hj root ig
  obtain_dep ⟨A',jA',gA'⟩ := (cmp.2 A₀ A).mp ea
  obtain_dep ⟨S',jS',gS'⟩ := (cmp.2 S₀ S).mp es
  have gA := lead.1.1.1.2 A₀ A' Aᵢ jA' jA ▸ gA'
  have gS := lead.1.1.1.2 S₀ S' Sᵢ jS' jS ▸ gS'
  have num := numbers.omega_image_mem_l I Z hw core.ext mdl dst tr leg
  obtain_dep ⟨s,hs,gs⟩ := leg.1.1.2.2 v (fn.1 2)
  have mem := ((dst.2 s S).mp ((leg.relation_l I Z hw mdl dst.1 gs gS).mp vs)).2.2
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have img : Rr_truth_d I N W φ (fun l => [m,A,s].get l) :=
    fn.map_l I Z hw mdl dst.1 leg (fn0_m_freeClosed _ _ _ rfl rfl rfl)
    (Fin.cases (num.2 m k mk) (Fin.cases gA (Fin.cases gs (fun i => Fin.elim0 i))))
  have ff := (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mp
    ((rr_truth_mem_l I tr dst φ (fn0_delta_l ..) (fun l => [m,A,s].get l)).mp img).2
  refine_pack ⟨i,v,g,s,m,uv,ig,gs,mem,su,fn0_function_l (ZF.modelsKP Z) ff,?_⟩
  intro l a lm la
  have mw : M.mem m ω := by
    obtain_dep ⟨m',h,mw⟩ := hw.1.2 n nw
    exact h.eq Z.1 su ▸ mw
  have lw := hw.transitive (ZF.modelsKP Z) m mw l lm
  obtain_dep ⟨l',_,ll⟩ := numbers.injection.1.2.2 l lw
  obtain_dep ⟨a',_,aa⟩ := numbers.injection.1.2.2 a (fx.bound_l la).2
  let ψ := it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have img : Rr_truth_d I N W ψ (fun p => [s,l,a].get p) :=
    (digit l a l' a' lm la ll aa).map_l I Z hw mdl dst.1 leg (it_prefix_digit_m_freeClosed _ _ _ rfl rfl rfl)
    (Fin.cases gs (Fin.cases (num.2 l l' ll) (Fin.cases (num.2 a a' aa) (fun i => Fin.elim0 i))))
  exact (it_prefix_digit_sat_l Z _ (.bound 0) (.bound 1) (.bound 2)).mp
    ((rr_truth_mem_l I tr dst ψ (it_prefix_digit_delta_l ..) (fun p => [s,l,a].get p)).mp img).2

/-- 全部有限检验在实际锥内合成一个投影枝。取并在背景中进行。 -/
theorem It_prefix_tests_d.projection_l {ω o c T Q G E B d N W P e A₀ S₀ A F S x C L : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (space : Fseq_space_d I ω A F) (treeS : Tree_d F S) (fx : Fn0_d ω ω x)
    (tests : It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L) : Tp_projection_d I ω ω A F S x := by
  let hw := tree.omega
  let K := ZF.modelsKP Z
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => L),fun _ => L⟩
  let φ : BinarySchema 2 := { code := closedₛ it_prefix_value_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat n s : φ.denote ρ n s ↔ It_prefix_value_d P L n s := readₛ it_prefix_value_sat_l Z ..
  have unique {n s t} (hs : It_prefix_value_d P L n s) (ht : It_prefix_value_d P L n t) : s = t := by
    obtain_dep ⟨u,i,v,g,nu,uv,ig,vs⟩ := hs
    obtain_dep ⟨u',i',v',g',nu',uv',ig',vt⟩ := ht
    have eq := tests.function.1.2 n u u' nu nu'
    subst u'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv uv'
    have eq := cone.function.2 i g g' ig ig'
    subst g'
    obtain_dep ⟨c,X,R,ic,mdl⟩ := tree.diagram.model_l Z (branch.subset i ((cone.domain i).mpr ⟨g,ig⟩))
    exact (cone.elementary i g c X R ig ic mdl).1.1.1.2 v s t vs vt
  have read n (nw : M.mem n ω) : ∃ s m, It_prefix_value_d P L n s ∧ M.mem s S ∧
      M.SuccessorOf m n ∧ M.IsSetFunctionFromTo I s m A ∧
      ∀ l a, M.mem l m → Rd_entry_d l a x → It_prefix_digit_d s l a := by
    obtain_dep ⟨u,_,nu⟩ := tests.function.2.2 n nw
    obtain_dep ⟨i,v,g,s,m,uv,ig,vs,hs,hm,fn,digits⟩ :=
      (tests.row n u nu).image_l Z tree empty branch cone dst tr root ea es nw fx
    exact_pack ⟨s,m,⟨u,i,v,g,nu,uv,ig,vs⟩,hs,hm,fn,digits⟩
  obtain_dep ⟨J,fn,entries⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := S)
    (fun n hn => by obtain_dep ⟨s,_,hs,_⟩ := read n hn; exact ⟨s,(sat n s).mpr hs⟩)
    (fun n _ s t hs ht => unique ((sat n s).mp hs) ((sat n t).mp ht)) (fun n s nw hs => by
      obtain_dep ⟨s',_,s'J,s'S,_⟩ := read n nw
      exact unique s'J ((sat n s).mp hs) ▸ s'S)
  have decode n s (ns : Rd_entry_d n s J) : It_prefix_value_d P L n s := (sat n s).mp ((entries n s).mp ns).2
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
    have leg := cone.elementary j h c X R jh jc mdl
    obtain_dep ⟨s',_,zs⟩ := leg.1.1.2.2 z (sub.1 0)
    have back := cone.commute i j f g h ijf ig jh a z s' az zs
    obtain_dep ⟨c',X',R',ic,m₀⟩ := tree.diagram.model_l Z (branch.subset i ((cone.domain i).mpr ⟨g,ig⟩))
    have eq := (cone.elementary i g c' X' R' ig ic m₀).1.1.1.2 a s' s back as
    have im : Rr_truth_d I N W (Formula.subset (.bound 0 : Term 2) (.bound 1)) (fun k => [s,t].get k) :=
      sub.map_l I Z hw mdl dst.1 leg (by simp -implicitDefEqProofs)
      (Fin.cases (eq ▸ zs) (Fin.cases bt (fun i => Fin.elim0 i)))
    exact (Formula.satisfies_subset_iff ..).mp ((rr_truth_mem_l I tr dst
      (Formula.subset (.bound 0 : Term 2) (.bound 1)) (.atom _ _ _) (fun k => [s,t].get k)).mp im).2
  obtain_dep ⟨D,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨q,un⟩ := KP.exists_union K D
  have value i a : Rd_entry_d i a q ↔ ∃ n s, Rd_entry_d n s J ∧ Rd_entry_d i a s := by
    constructor
    · rintro ⟨p,ip,hp⟩
      obtain_dep ⟨s,hs,sp⟩ := (un p).mp hp
      obtain_dep ⟨n,ns⟩ := (ran s).mp hs
      exact ⟨n,s,ns,⟨p,ip,sp⟩⟩
    · rintro ⟨n,s,ns,p,ip,sp⟩
      exact ⟨p,ip,(un p).mpr ⟨s,(ran s).mpr ⟨n,ns⟩,sp⟩⟩
  have lift {i a n s} (ns : Rd_entry_d n s J) (ia : Rd_entry_d i a s) : Rd_entry_d i a q :=
    (value i a).mpr ⟨n,s,ns,ia⟩
  have bound {i a} (ia : Rd_entry_d i a q) : M.mem i ω ∧ M.mem a A := by
    obtain_dep ⟨n,s,ns,ia⟩ := (value i a).mp ia
    obtain_dep ⟨m,su,fs,_⟩ := shape ns
    obtain_dep ⟨m',h,mw⟩ := hw.1.2 n (fn.input_mem_of_pairMember ns)
    exact ⟨hw.transitive K m (h.eq Z.1 su ▸ mw) i (fs.input_mem_of_pairMember ia),fs.output_mem_of_pairMember ia⟩
  have fq : M.IsSetFunctionFromTo I q ω A := by
    refine ⟨⟨?_,?_⟩,?_ ,?_⟩
    · intro p hp
      obtain_dep ⟨s,hs,sp⟩ := (un p).mp hp
      obtain_dep ⟨n,ns⟩ := (ran s).mp hs
      obtain_dep ⟨_,_,fs,_⟩ := shape ns
      exact fs.1.1 p sp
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
        subst m
        exact fs.1.2 i a b sa ((fn.1.2 n s t ns mt).symm ▸ tb)
      · exact ft.1.2 i a b (push (align nm ns mt) sa) tb
      · exact fs.1.2 i a b sa (push (align mn mt ns) tb)
    · intro i
      refine ⟨fun iw => ?_,fun ⟨a,ia⟩ => (bound ia).1⟩
      obtain_dep ⟨s,_,is⟩ := fn.2.2 i iw
      obtain_dep ⟨_,su,fs,_⟩ := shape is
      obtain_dep ⟨a,_,ia⟩ := fs.2.2 i su.predecessor_mem
      exact ⟨a,lift is ia⟩
    · intro i iw
      obtain_dep ⟨s,_,is⟩ := fn.2.2 i iw
      obtain_dep ⟨_,su,fs,_⟩ := shape is
      obtain_dep ⟨a,ha,ia⟩ := fs.2.2 i su.predecessor_mem
      exact ⟨a,ha,lift is ia⟩
  refine ⟨q,fq,?_,fn0_function_l K fx,?_⟩
  · intro s hs sq
    obtain_dep ⟨n,nw,fs⟩ := (space s).mp hs
    obtain_dep ⟨t,ht,nt⟩ := fn.2.2 n nw
    obtain_dep ⟨_,su,ft,_⟩ := shape nt
    refine treeS.2 t ht s hs (fun p hp => ?_)
    obtain_dep ⟨i,a,ia⟩ := fs.1.1 p hp
    obtain_dep ⟨b,_,ib⟩ := ft.2.2 i ((su i).mpr (.inl (fs.input_mem_of_pairMember ⟨p,ia,hp⟩)))
    have eq := fq.1.2 i a b ⟨p,ia,sq p hp⟩ (lift nt ib)
    obtain_dep ⟨p',ip',hp'⟩ := eq.symm ▸ ib
    exact kpair_unique_l M Z.1 ip' ia ▸ hp'
  · intro i a
    have push {a} (ia : Rd_entry_d i a x) : ∃ v b, Rd_entry_d i v q ∧ KPair_d M v a b := by
      obtain_dep ⟨s,_,is⟩ := fn.2.2 i (fx.bound_l ia).1
      obtain_dep ⟨_,su,_,digits⟩ := shape is
      obtain_dep ⟨v,b,iv,ab⟩ := (it_prefix_digit_iff_l).mp (digits i a su.predecessor_mem ia)
      exact ⟨v,b,lift is iv,ab⟩
    refine ⟨push,?_⟩
    rintro ⟨v,b,iv,pair⟩
    obtain_dep ⟨a',_,ia'⟩ := fx.2.1 i (fq.input_mem_of_pairMember iv)
    obtain_dep ⟨v',b',iv',pair'⟩ := push ia'
    have eq := fq.1.2 i v' v iv' iv
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'

end YesMetaZFC.SetTheory.LargeCardinal
