import YesMetaZFC.SetTheory.Descriptive.Game.AnswerContinuity
import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderRules
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定收益的实数满射秩界

只用先手应答码 r 和固定的逐位配对图 K。将第二方写出的实数解为
实数对，先手应答落在 X 的补集时记一条边。对这样得到的所有良基关系，
同时收集点秩与全部点秩的值域，令后者本身也严格小于共同界。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Wg_edge_d / wg_edge_m (ω B F E V L R K X r x y) in M using I :=
  ⟪∃ t ∈ B, Rp_d(K,x,y,t) ∧ ∃ u ∈ B, alt_reply_sat_l[true] (ω,B,F,E,V,L,R,r,u,t) ∧ u ∉ X⟫

set_predicate Wg_graph_d / wg_graph_m (ω B F E V L R K X r A) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(A) ∧ (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,A) ↔
    x ∈ B ∧ y ∈ B ∧ Wg_edge_d(ω,B,F,E,V,L,R,K,X,r,x,y))⟫

set_predicate Wg_size_d / wg_size_m (B A U α) in M using I :=
  ⟪wf_rel_sat_l(B,A) ∧ wr_sat_l(B,A,U) ∧ Formula.satisfies_isOrdinal_iff(α) ∧
    Formula.satisfies_isFunctionFromTo_iff(U,B,α) ∧ (∀ β ∈ α, ∃ x ∈ B, Rd_entry_d(x,β,U))⟫

set_predicate Wg_ranks_d / wg_ranks_m (ω B F E V L R K X r U α) in M using I :=
  ⟪∃ A, Wg_graph_d(ω,B,F,E,V,L,R,K,X,r,A) ∧ Wg_size_d(B,A,U,α)⟫

/-- 三种输出分别是自然数、某实数的秩和整个秩值域。 -/
set_predicate Wg_output_d / wg_output_m (ω B F E V L R K X z o D c a) in M using I :=
  ⟪(∃ r, Mc_addr_d(B,K,c,z,z,r,r,r) ∧ Rd_entry_d(r,a,D)) ∨
    (∃ r x U α, Mc_addr_d(B,K,c,z,o,r,x,x) ∧ Wg_ranks_d(ω,B,F,E,V,L,R,K,X,r,U,α) ∧ Rd_entry_d(x,a,U)) ∨
    (∃ r U, Mc_addr_d(B,K,c,o,z,r,r,r) ∧ Wg_ranks_d(ω,B,F,E,V,L,R,K,X,r,U,a))⟫

structure Wg_bound_d (ω B F E V L R K X ρ : M.Domain) : Prop where
  frame : Alt_base_d I ω B F E V L R
  pair : Npair_d I ω K
  ordinal : M.IsOrdinal ρ
  infinite : M.MemberSubset ω ρ
  surj : ∃ p, Ao_onto_d I B ρ p
  bound : ∀ r U α, M.mem r B → Wg_ranks_d I ω B F E V L R K X r U α → M.mem α ρ

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ wg_graph_l (ω B F E V L R K X r : M.Domain) :
    ∃ A, Wg_graph_d I ω B F E V L R K X r A := by
  obtainₛ A, rel, edges := ⟪x, y ∈ B | Wg_edge_d(ω,B,F,E,V,L,R,K,X,r,x,y)⟫ using I
  exact ⟨A,rel.1,edges⟩

theoremₛ wg_size_l {B A} (wf : Wf_rel_d B A) : ∃ U α, Wg_size_d I B A U α := by
  obtain ⟨α,U,ord,fn,onto,rank⟩ := wr_exists_l I hZF wf
  exact ⟨U,α,wf,rank,ord,fn,onto⟩

theoremₛ Wg_ranks_d.unique_l {ω B F E V L R K X r U α U' α'}
    (a : Wg_ranks_d I ω B F E V L R K X r U α) (b : Wg_ranks_d I ω B F E V L R K X r U' α') :
    U = U' ∧ α = α' := by
  obtain ⟨A,ha,wf,rank,_,fn,onto⟩ := a
  obtain ⟨A',hb,_,rank',_,fn',onto'⟩ := b
  have eq := ha.1.eq_of_pairMember_iff hZF.1 hb.1 (fun x y => (ha.2 x y).trans (hb.2 x y).symm)
  subst A'
  have e := wr_unique_l I hZF wf rank rank'
  subst U'
  refine ⟨rfl,hZF.1.eq_of_same_members _ _ fun i => ⟨?_,?_⟩⟩
  · exact fun hi => (onto i hi).elim fun x hx => fn'.output_mem_of_pairMember hx.2
  · exact fun hi => (onto' i hi).elim fun x hx => fn.output_mem_of_pairMember hx.2

theoremₛ Wg_output_d.unique_l {ω B F E V L R K X z o D c a b}
    (base : Baire_d I ω B) (pair : Npair_d I ω K) (ne : z ≠ o) (fn : Ao_onto_d I B ω D)
    (h : Wg_output_d I ω B F E V L R K X z o D c a) (k : Wg_output_d I ω B F E V L R K X z o D c b) :
    a = b := by
  rcases h with ⟨r,s,ra⟩ | ⟨r,x,U,α,s,u,xa⟩ | ⟨r,U,s,u⟩ <;>
    rcases k with ⟨r',s',rb⟩ | ⟨r',x',U',α',s',u',xb⟩ | ⟨r',U',s',u'⟩ <;>
    obtain ⟨i,j,er,ex,_⟩ := s.injective_l hZF base pair s' <;>
    first | exact (ne i).elim | exact (ne i.symm).elim | exact (ne j).elim | exact (ne j.symm).elim | skip
  · exact fn.1.1.2 _ _ _ ra (er.symm ▸ rb)
  · subst r' x'
    have eq := (u.unique_l hZF u').1
    obtain ⟨_,_,_,_,_,funU,_⟩ := u
    exact funU.1.2 _ _ _ xa (eq.symm ▸ xb)
  · subst r'
    exact (u.unique_l hZF u').2

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 值域本身传递。较小的每个序数都是一个点秩或自然数，不用选择代表列。 -/
theoremₛ wg_bound_l {ω B F E V L R K} (frame : Alt_base_d I ω B F E V L R)
    (pair : Npair_d I ω K) (X : M.Domain) : ∃ ρ, Wg_bound_d I ω B F E V L R K X ρ := by
  have kp := ZF.modelsKP hZF
  have base := frame.baire
  obtain ⟨z,o,hz,ho,ne⟩ := baire_distinct_l hZF base
  obtain ⟨D,fn⟩ := ao_omega_l hZF base
  obtain ⟨k,hk,kw⟩ := base.1.1.1
  obtainₛ ρ,range,f,funF,edge := ⟪c ∈ B ↦ a |
    Wg_output_d(ω,B,F,E,V,L,R,K,X,z,o,D,c,a) ∨
      (¬ (∃ b, Wg_output_d(ω,B,F,E,V,L,R,K,X,z,o,D,c,b))) ∧ a = k⟫ using I
  case total =>
    intro c _
    by_cases h : ∃ a, Wg_output_d I ω B F E V L R K X z o D c a
    · exact h.imp fun _ hit => Or.inl hit
    · exact ⟨k,Or.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro c _ a b (u | ⟨miss,rfl⟩) (v | ⟨none,rfl⟩)
    · exact u.unique_l hZF base pair ne fn v
    · exact (none ⟨_,u⟩).elim
    · exact (miss ⟨_,v⟩).elim
    · rfl
  have infinite : M.MemberSubset ω ρ := by
    intro i hi
    obtain ⟨r,hr,ri⟩ := fn.2 i hi
    obtain ⟨c,hc,addr⟩ := mc_addr_l hZF base pair hz hz hr hr hr
    exact (range i).mpr ⟨c,hc,Or.inl (Or.inl ⟨r,addr,ri⟩)⟩
  have rank_mem r U α (hr : M.mem r B) (size : Wg_ranks_d I ω B F E V L R K X r U α) :
      M.mem α ρ ∧ M.MemberSubset α ρ := by
    obtain ⟨c,hc,addr⟩ := mc_addr_l hZF base pair ho hz hr hr hr
    refine ⟨(range α).mpr ⟨c,hc,Or.inl (Or.inr (Or.inr ⟨r,U,addr,size⟩))⟩,?_⟩
    intro i hi
    have ⟨_,_,_,_,_,_,onto⟩ := size
    obtain ⟨x,hx,xi⟩ := onto i hi
    obtain ⟨d,hd,code⟩ := mc_addr_l hZF base pair hz ho hr hx hx
    exact (range i).mpr ⟨d,hd,Or.inl (Or.inr (Or.inl ⟨r,x,U,α,code,size,xi⟩))⟩
  have closed i (hi : M.mem i ρ) : M.IsOrdinal i ∧ M.MemberSubset i ρ := by
    have nat (h : M.mem i ω) :=
      And.intro (base.1.members_areOrdinals kp i h) (show M.MemberSubset i ρ from
        fun j hj => infinite _ (base.1.transitive kp _ h _ hj))
    obtain ⟨c,_,ok | ⟨_,eq⟩⟩ := (range i).mp hi
    · rcases ok with ⟨r,_,ri⟩ | ⟨r,x,U,α,addr,u,xi⟩ | ⟨r,U,addr,u⟩
      · exact nat (fn.1.output_mem_of_pairMember ri)
      · have ⟨_,_,_,_,ord,g,_⟩ := u
        have ia := g.output_mem_of_pairMember xi
        have sub := (rank_mem r U α addr.2.2.1 u).2
        exact ⟨ord.mem ia,fun j hj => sub j (ord.transitive i ia j hj)⟩
      · have ⟨_,_,_,_,ord,_⟩ := u
        exact ⟨ord,(rank_mem r U i addr.2.2.1 u).2⟩
    · exact nat (eq.symm ▸ kw)
  have ord := KP.ordinal_of_transitive_l kp (A := ρ) (fun i hi => (closed i hi).2) (fun i hi => (closed i hi).1)
  exact ⟨ρ,frame,pair,ord,infinite,⟨f,funF,fun i hi => (range i).mp hi |>.imp
    fun c h => ⟨h.1,(edge c i).mpr h⟩⟩,fun r U α hr h => (rank_mem r U α hr h).1⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 只记录严格保序的标号。上方模型无需重算下方模型给出的序型。 -/
structure Wg_short_d (J : kpair_convention_l.Interpretation M) (ω B F E V L R K X ρ : M.Domain) : Prop where
  frame : Alt_base_d J ω B F E V L R
  pair : Npair_d J ω K
  ordinal : M.IsOrdinal ρ
  infinite : M.MemberSubset ω ρ
  bound : ∀ r A, M.mem r B → Wg_graph_d J ω B F E V L R K X r A → Wf_rel_d B A →
    ∃ α U, M.mem α ρ ∧ M.IsSetFunctionFromTo J U B α ∧
      ∀ x y i j, Rd_entry_d x y A → Rd_entry_d x i U → Rd_entry_d y j U → M.mem i j

theoremₛ Wg_bound_d.short_l {ω B F E V L R K X ρ} (h : Wg_bound_d I ω B F E V L R K X ρ) :
    Wg_short_d I ω B F E V L R K X ρ := by
  refine ⟨h.frame,h.pair,h.ordinal,h.infinite,?_⟩
  intro r A hr rel wf
  obtain ⟨U,α,size⟩ := wg_size_l hZF wf
  refine ⟨α,U,h.bound r U α hr ⟨A,rel,size⟩,size.2.2.2.1,?_⟩
  intro x y i j xy xi yj
  exact ((size.2.1.2.2 y j yj).2 i).mpr ⟨x,i,((rel.2 x y).mp xy).1,xy,xi,Or.inl rfl⟩

end YesMetaZFC.SetTheory.Descriptive
