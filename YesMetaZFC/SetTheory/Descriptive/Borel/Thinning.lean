import YesMetaZFC.SetTheory.Descriptive.Borel.Essential
import YesMetaZFC.SetTheory.Ord.SubsetRank
open scoped YesMetaZFC.Tactic.Slim

/-! # 对序数索引的并只保留首次出现的点

原码族可为部分函数。把仍有新点的下标按原次序编号，所得并的值不变。
构造出的新图由公式唯一决定，无需同时对各个非空差集选择实数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate Ib_fresh_d / ib_fresh_m (ω A S B G i) in M using J :=
  ⟪∃ x ∈ B, ∃ c, Rd_entry_d(i,c,G) ∧ Bsat_d(ω,A,S,c,x) ∧
    ∀ j ∈ i, ∀ d, Rd_entry_d(j,d,G) → ¬ Bsat_d(ω,A,S,d,x)⟫

set_predicate Ib_thin_d / ib_thin_m (ω A S B α G C τ r H) in M using J :=
  ⟪(∀ i, i ∈ C ↔ i ∈ α ∧ Ib_fresh_d(ω,A,S,B,G,i)) ∧ Or_subset_rank_d(C,τ,r) ∧
    Formula.satisfies_isRelation_iff(H) ∧
    (∀ j c, Rd_entry_d(j,c,H) ↔ ∃ i ∈ C, Rd_entry_d(i,j,r) ∧ Rd_entry_d(i,c,G))⟫

set_predicate Ib_join_d / ib_join_m (ω A S B α G c) in M using J :=
  ⟪∃ C τ r H, Ib_thin_d(ω,A,S,B,α,G,C,τ,r,H) ∧ Bsup_d(ω,H,c)⟫

/-- 容量条件说不存在恰有 ρ 个阶段且每步都增加新点的码族。 -/
noncomputable def Ib_gap_d (ω ρ A S B : M.Domain) : Prop :=
  ∀ G, Bfam_d J ω ρ A S G → ¬ ∀ i, M.mem i ρ → ∃ x, M.mem x B ∧ Ib_new_d J ω A S G i x

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ ib_thin_l {ω A S B α G} (ord : M.IsOrdinal α) (fam : Bfam_d I ω α A S G) :
    ∃ C τ r H, Ib_thin_d I ω A S B α G C τ r H ∧ Bfam_d I ω τ A S H := by
  letₛ C := ⟪i ∈ α | Ib_fresh_d(ω,A,S,B,G,i)⟫ using I
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l I hZF ord (fun i hi => ((hC i).mp hi).1)
  obtainₛ V from bcode_universe_l I hZF ω A S
  letₛ H := ⟪p ∈ (τ × V as D) | ∃ j ∈ τ, ∃ c ∈ V, KPair_d(p,j,c) ∧
    ∃ i ∈ C, Rd_entry_d(i,j,r) ∧ Rd_entry_d(i,c,G)⟫ using I
  have rel : M.IsSetRelation I H := fun p hp => by
    obtain ⟨a,_,b,_,pair⟩ := (hD p).mp ((hH p).mp hp).1
    exact ⟨a,b,pair⟩
  have graph j c : Rd_entry_d j c H ↔ ∃ i, M.mem i C ∧ Rd_entry_d i j r ∧ Rd_entry_d i c G := by
    constructor
    · rintro ⟨p,pair,hp⟩
      obtain ⟨_,j',_,c',_,pair',hit⟩ := (hH p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact hit
    · rintro ⟨i,hi,ij,ic⟩
      obtain ⟨p,pair⟩ := (I).total j c
      have hj := rank.2.1.1.1.output_mem_of_pairMember ij
      have hc := (hV c).mpr (fam.2 i c ic).2
      exact ⟨p,pair,(hH p).mpr ⟨(hD p).mpr ⟨j,hj,c,hc,pair⟩,j,hj,c,hc,pair,i,hi,ij,ic⟩⟩
  refine ⟨C,τ,r,H,⟨hC,rank,rel,graph⟩,⟨rel,?_⟩,?_⟩
  · intro j c d jc jd
    obtain ⟨i,_,ij,ic⟩ := (graph j c).mp jc
    obtain ⟨k,_,kj,kd⟩ := (graph j d).mp jd
    exact fam.1.2 i c d ic (rank.2.1.1.2 k i j kj ij ▸ kd)
  · intro j c jc
    obtain ⟨i,_,ij,ic⟩ := (graph j c).mp jc
    exact ⟨rank.2.1.1.1.output_mem_of_pairMember ij,(fam.2 i c ic).2⟩

variable {ω A S B α G C τ r H : M.Domain}
    (ord : M.IsOrdinal α) (thin : Ib_thin_d I ω A S B α G C τ r H)
include ord thin

theoremₛ Ib_thin_d.equivalent_l (fam : Bfam_d I ω α A S G) {x} (hx : M.mem x B) :
    (∃ j c, Rd_entry_d j c H ∧ Bsat_d I ω A S c x) ↔ ∃ i c, Rd_entry_d i c G ∧ Bsat_d I ω A S c x := by
  constructor
  · rintro ⟨j,c,jc,h⟩
    obtain ⟨i,_,_,ic⟩ := (thin.2.2.2 j c).mp jc
    exact ⟨i,c,ic,h⟩
  · rintro ⟨i,c,ic,h⟩
    letₛ U := ⟪a ∈ α | ∃ d, Rd_entry_d(a,d,G) ∧ Bsat_d(ω,A,S,d,x)⟫ using I
    obtain ⟨a,ha,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF)
      ⟨i,(hU i).mpr ⟨(fam.2 i c ic).1,c,ic,h⟩⟩
    obtain ⟨aa,d,ad,dx⟩ := (hU a).mp ha
    have ac := (thin.1 a).mpr ⟨aa,x,hx,d,ad,dx,fun b ba t bt tx =>
      min b ((hU b).mpr ⟨ord.transitive a aa b ba,t,bt,tx⟩) ba⟩
    obtain ⟨j,_,aj⟩ := thin.2.1.2.1.1.1.2.2 a ac
    exact ⟨j,d,(thin.2.2.2 j d).mpr ⟨a,ac,aj,ad⟩,dx⟩

theoremₛ Ib_thin_d.bound_l {ρ} (o : M.IsOrdinal ρ)
    (family : Bfam_d I ω τ A S H) (cap : M.MemberSubset α ρ ∨ Ib_gap_d I ω ρ A S B) :
    M.MemberSubset τ ρ := by
  have rank := thin.2.1
  rcases cap with sub | gap
  · have below := (or_subset_rank_below_l I hZF ord (fun i hi => ((thin.1 i).mp hi).1) rank).2
    exact fun i hi => sub i (below i hi)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) rank.1 o with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact o.transitive τ lt
  · obtainₛ U,cut := ⟪H ↾ ρ⟫ using I
    have fam : Bfam_d I ω ρ A S U := by
      refine ⟨⟨cut.1,fun i x y ix iy => family.1.2 _ _ _ ((cut.2 _ _).mp ix).2 ((cut.2 _ _).mp iy).2⟩,?_⟩
      intro i c ic
      obtain ⟨hi,hit⟩ := (cut.2 i c).mp ic
      exact ⟨hi,(family.2 i c hit).2⟩
    apply False.elim
    apply gap U fam
    intro j hj
    obtain ⟨i,hi,ij⟩ := rank.2.1.2 j (rank.1.transitive ρ gt j hj)
    obtain ⟨_,x,hx,c,ic,cx,fresh⟩ := (thin.1 i).mp hi
    have ju := (cut.2 j c).mpr ⟨hj,(thin.2.2.2 j c).mpr ⟨i,hi,ij,ic⟩⟩
    refine ⟨x,hx,⟨j,c,Or.inr rfl,ju,cx⟩,?_⟩
    rintro k kj ⟨l,d,lk,ld,dx⟩
    have lj : M.mem l j := lk.elim ((o.mem hj).transitive k kj l) (fun eq => eq.symm ▸ kj)
    obtain ⟨a,_,al,ad⟩ := (thin.2.2.2 l d).mp ((cut.2 l d).mp ld).2
    obtain ⟨b,_,bi,bl⟩ := (rank.2.2 i j ij l).mp lj
    exact fresh b bi d (rank.2.1.1.2 a b l al bl ▸ ad) dx

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ib_join_d.unique_l {ω A S B α G c d} (ord : M.IsOrdinal α)
    (h : Ib_join_d I ω A S B α G c) (k : Ib_join_d I ω A S B α G d) : c = d := by
  obtain ⟨C,τ,r,H,thin,join⟩ := h
  obtain ⟨C',τ',r',H',thin',join'⟩ := k
  have eq := hZF.1.eq_of_same_members C C' fun a => (thin.1 a).trans (thin'.1 a).symm
  subst C'
  have rank := thin.2.1
  have rank' := thin'.2.1
  have same a i j (ai : Rd_entry_d a i r) (aj : Rd_entry_d a j r') : i = j :=
    or_subset_rank_restrict_l I hZF ord (fun b =>
      ⟨fun hb => ⟨hb,((thin.1 b).mp hb).1⟩,And.left⟩) rank rank' ai aj
  have sameGraph i t : Rd_entry_d i t H ↔ Rd_entry_d i t H' := by
    refine (thin.2.2.2 i t).trans ((Iff.intro ?_ ?_).trans (thin'.2.2.2 i t).symm)
    · rintro ⟨a,ha,ai,ht⟩
      obtain ⟨j,_,aj⟩ := rank'.2.1.1.1.2.2 a ha
      exact ⟨a,ha,(same a i j ai aj).symm ▸ aj,ht⟩
    · rintro ⟨a,ha,ai,ht⟩
      obtain ⟨j,_,aj⟩ := rank.2.1.1.1.2.2 a ha
      exact ⟨a,ha,same a j i aj ai ▸ aj,ht⟩
  have e := thin.2.2.1.eq_of_pairMember_iff hZF.1 thin'.2.2.1 sameGraph
  exact bsup_unique_l I hZF.1 join (e.symm ▸ join')

structure Ib_closure_d (J : kpair_convention_l.Interpretation M) (ω ρ A S B α : M.Domain) : Prop where
  space : Ib_space_d J ω ρ A S
  target : M.IsOrdinal ρ
  source : M.IsOrdinal α
  bound : M.MemberSubset α ρ ∨ Ib_gap_d J ω ρ A S B

theoremₛ Ib_closure_d.join_l {ω ρ A S B α G} (env : Ib_closure_d I ω ρ A S B α)
    (family : Bfam_d I ω α A S G) :
    ∃ c, Ib_join_d I ω A S B α G c ∧ Bcode_d I ω A S c ∧ ∀ x, M.mem x B →
      (Bsat_d I ω A S c x ↔ ∃ i d, Rd_entry_d i d G ∧ Bsat_d I ω A S d x) := by
  obtain ⟨C,τ,r,H,thin,new⟩ := ib_thin_l hZF (B := B) env.source family
  have sub := thin.bound_l hZF env.source env.target new env.bound
  have fam : Bfam_d I ω ρ A S H :=
    ⟨new.1,fun i d id => ⟨sub i (new.2 i d id).1,(new.2 i d id).2⟩⟩
  obtain ⟨c,join,valid,read⟩ := bsup_exists_l I hZF env.space.clock env.space.addresses fam
  exact ⟨c,⟨C,τ,r,H,thin,join⟩,valid,
    fun x hx => (read x).trans (thin.equivalent_l hZF env.source family hx)⟩

/-- 若 X 在同一字母表上尚无代码，Wadge 比较就给出所有别的并节点的容量界。 -/
theoremₛ Wg_short_d.gap_of_not_borel_l {ω B S E V L R K X ρ A} (ad : AD_d I)
    (short : Wg_short_d I ω B S E V L R K X ρ) (sub : M.MemberSubset X B)
    (addr : Fseq_space_d I ω ρ A) (bad : ¬ Borel_d I ω A S B X) :
    Ib_gap_d I ω ρ A S B :=
  fun _ fam fresh => bad (short.gap_l hZF ad sub addr fam fresh)

end YesMetaZFC.SetTheory.Descriptive
