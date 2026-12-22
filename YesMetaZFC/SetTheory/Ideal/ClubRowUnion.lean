import YesMetaZFC.SetTheory.Ideal.ClubNondecreasing
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 由一族有界初段取短闭无界集

P 的每一行是 θ 的真初段，它们合起来覆盖 θ。
把前 j 行的并作为第 j 项，在首次覆盖 θ 以前截断。
序列连续非降，且每个切口可以由此前各行逐点重算。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {κ θ ρ P D F C i j a b x y z ξ : M.Domain}

structure Oc_rows_d (κ θ P : M.Domain) : Prop where
  down : ∀ i x y, M.mem i κ → M.mem y θ → M.mem x y → M.PairMember I i y P → M.PairMember I i x P
  short : ∀ i, M.mem i κ → ∃ y, M.mem y θ ∧ ¬ M.PairMember I i y P
  cover : ∀ x, M.mem x θ → ∃ i, M.mem i κ ∧ M.PairMember I i x P

set_predicate Oc_row_union_d / oc_row_union_m (θ P j a) in M using I :=
  ⟪∀ x, x ∈ a ↔ x ∈ θ ∧ ∃ i ∈ j, Formula.satisfies_orderedPairMem_iff(i,x,P)⟫

private set_predicate Oc_proper_d / oc_proper_m (θ P j) in M using I :=
  ⟪∃ x ∈ θ, ∀ i ∈ j, ¬ Formula.satisfies_orderedPairMem_iff(i,x,P)⟫

variable (Z : M.Models ZF) (lk : M.IsLimitOrdinal κ) (o : M.IsOrdinal θ) (t : Oc_rows_d I κ θ P)
local_alias "k" => ZF.modelsKP Z
include Z lk o t

/-- 每个 x 在某一行首次出现。包含这一行的最短前缀仍有遗漏。 -/
private theoremₛ Oc_rows_d.reach_l (xt : M.mem x θ) :
    ∃ j, M.mem j κ ∧ Oc_proper_d I θ P j ∧ ∃ i, M.mem i j ∧ M.PairMember I i x P := by
  obtainₛ S,read := ⟪i ∈ κ | ⟨i,x⟩[_] ∈ P⟫ using I
  obtain_dep ⟨i,ik,ix⟩ := t.cover x xt
  obtain_dep ⟨l,ls,first⟩ := KP.mem_minimal_exists_d k ⟨i,(read i).mpr ⟨ik,ix⟩⟩
  obtain ⟨hl,lx⟩ := (read l).mp ls
  obtain_dep ⟨j,_,step⟩ := KP.ordinal_successor_l k (lk.1.mem hl)
  refine ⟨j,oc_succ_in_lim_l k lk hl step,?_,l,step.predecessor_mem,lx⟩
  obtain_dep ⟨y,yt,miss⟩ := t.short l hl
  have xy : M.mem x y := by
    rcases o.compare_eq_l Z.1 xt yt with eq | lt | gt
    · exact (miss (eq ▸ lx)).elim
    · exact lt
    · exact (miss (t.down l y x hl xt gt lx)).elim
  refine ⟨y,yt,fun r rj ry => ?_⟩
  rcases (step r).mp rj with rl | eq
  · have rk := lk.1.transitive l hl r rl
    exact first r ((read r).mpr ⟨rk,t.down r x y rk yt xy ry⟩) rl
  · exact miss (Z.1.eq_of_same_members r l eq ▸ ry)

private theoremₛ Oc_rows_d.value_l (jk : M.mem j κ) (h : Oc_proper_d I θ P j) :
    ∃ a, M.mem a θ ∧ Oc_row_union_d I θ P j a := by
  obtainₛ a,read := ⟪x ∈ θ | ∃ i ∈ j, ⟨i,x⟩[_] ∈ P⟫ using I
  have od := o.of_transitive_subset (subset := a) (fun x hx => ((read x).mp hx).1) (by
    intro y hy x xy
    obtain_dep ⟨yt,i,ij,iy⟩ := (read y).mp hy
    exact (read x).mpr ⟨o.transitive y yt x xy,i,ij,t.down i x y (lk.1.transitive j jk i ij) yt xy iy⟩)
  obtain_dep ⟨x,xt,miss⟩ := h
  have no (xa : M.mem x a) : False := ((read x).mp xa).2.elim fun i a => miss i a.1 a.2
  rcases KP.ordinal_trichotomy_l k od o with eq | lt | gt
  · exact (no (eq.symm ▸ xt)).elim
  · exact ⟨a,lt,read⟩
  · exact (no (od.transitive θ gt x xt)).elim


theoremₛ Oc_rows_d.sequence_l :
    ∃ ρ F, M.MemberSubset ρ κ ∧ M.IsOrdinal ρ ∧ M.IsSetFunctionFromTo I F ρ θ ∧
      (∀ j a, M.PairMember I j a F → Oc_row_union_d I θ P j a) ∧
      (∀ x, M.mem x θ → ∃ j a, M.PairMember I j a F ∧ M.mem x a) := by
  obtainₛ ρ,dom := ⟪j ∈ κ | Oc_proper_d(θ,P,j)⟫ using I
  obtainₛ (point) F,fn,read := ⟪j ∈ ρ ↦ a ∈ θ | Oc_row_union_d(θ,P,j,a)⟫ using I
  case value =>
    intro j jr
    obtain ⟨jk,h⟩ := (dom j).mp jr
    obtain_dep ⟨a,ha,un⟩ := t.value_l I Z lk o jk h
    exact ⟨a,ha,un,fun b u => Z.1.eq_of_same_members a b fun x => (un x).trans (u x).symm⟩
  have at' j a (ja : M.PairMember I j a F) := ((read j a).mp ja).2
  have sub : M.MemberSubset ρ κ := fun _ h => ((dom _).mp h).1
  have ord := lk.1.of_transitive_subset sub (by
    intro j jr i ij
    obtain_dep ⟨jk,x,xt,miss⟩ := (dom j).mp jr
    exact (dom i).mpr ⟨lk.1.transitive j jk i ij,x,xt,fun r ri => miss r ((lk.1.mem jk).transitive i ij r ri)⟩)
  refine ⟨ρ,F,sub,ord,fn,at',?_⟩
  intro x xt
  obtain_dep ⟨j,jk,h,i,ij,ix⟩ := t.reach_l I Z lk o xt
  obtain_dep ⟨a,_,ja⟩ := fn.2.2 j ((dom j).mpr ⟨jk,h⟩)
  exact ⟨j,a,ja,(at' j a ja x).mpr ⟨xt,i,ij,ix⟩⟩

/-- 连续非降列给出短 club，并保留每个真初段的逐行读法。 -/
theoremₛ Oc_rows_d.club_l :
    ∃ C, Oc_club_d θ C ∧ (∃ τ r, Or_subset_rank_d I C τ r ∧ M.MemberSubset τ κ) ∧
      ∀ ξ, M.mem ξ θ → ∃ i a, M.mem i κ ∧ M.mem a θ ∧ Oc_row_union_d I θ P i a ∧
        ∀ y, M.mem y C ∧ M.mem y ξ ↔ ∃ j, M.mem j i ∧ Oc_row_union_d I θ P j y := by
  obtain_dep ⟨ρ,F,rk,ord,fn,read,reach⟩ := t.sequence_l I Z lk o
  have seq : M.IsOrdinalValuedSequence I F ρ := ⟨⟨ord,fn.1,fn.2.1⟩,
    fun _ _ _ h => o.mem (fn.output_mem_of_pairMember h)⟩
  have mono {i j a b} (ij : M.mem i j) (ia : M.PairMember I i a F) (jb : M.PairMember I j b F) :
      M.MemberSubset a b := by
    intro z za
    obtain_dep ⟨zt,r,ri,rz⟩ := (read i a ia z).mp za
    exact (read j b jb z).mpr ⟨zt,r,(ord.mem (fn.input_mem_of_pairMember jb)).transitive i ij r ri,rz⟩
  have nd : M.IsNondecreasingOrdinalSequence I F ρ := by
    refine ⟨seq,fun i _ j _ ij a b ia jb => ?_⟩
    have at' := fn.output_mem_of_pairMember ia
    have bt := fn.output_mem_of_pairMember jb
    exact (o.compare_eq_l Z.1 at' bt).elim Or.inl fun h =>
      .inr (h.resolve_right fun ba => KP.mem_irrefl_d k b (mono ij ia jb _ ba))
  have cont : M.IsContinuousOrdinalSequence I F ρ := by
    refine ⟨seq,?_⟩
    rintro i ir a ⟨lim,ia⟩
    obtainₛ g,res := ⟪F ↾ i⟫ using I
    have ig := ord.transitive i ir
    obtainₛ D,d := ⟪ranₛ(g)⟫ via res.isSetFunctionFromTo fn ig
    refine ⟨g,D,res,d,fun x => ⟨fun xa => ?_,?_⟩⟩
    · obtain_dep ⟨xt,r,ri,rx⟩ := (read i a ia x).mp xa
      obtain_dep ⟨j,ji,rj⟩ := lim.2.2 r ri
      obtain_dep ⟨b,_,jb⟩ := fn.2.2 j (ig _ ji)
      exact ⟨b,(d b).mpr ⟨j,(res.2 j b).mpr ⟨ji,jb⟩⟩,(read j b jb x).mpr ⟨xt,r,rj,rx⟩⟩
    · rintro ⟨b,bd,xb⟩
      obtain_dep ⟨j,jb⟩ := (d b).mp bd
      obtain ⟨ji,e⟩ := (res.2 j b).mp jb
      exact mono ji e ia x xb
  obtainₛ C,ran := ⟪ranₛ(F)⟫ via fn
  have sub : M.MemberSubset C θ := fun x h => ((ran x).mp h).elim fun _ jx => fn.output_mem_of_pairMember jx
  have un : Oc_unbounded_d θ C := by
    intro x xt
    obtain_dep ⟨j,a,ja,xa⟩ := reach x xt
    exact ⟨a,(ran a).mpr ⟨j,ja⟩,xa⟩
  obtain_dep ⟨τ,r,rank⟩ := or_subset_rank_l I Z o sub
  refine ⟨C,oc_nondecreasing_range_l I Z nd cont ran o sub un,
    ⟨τ,r,rank,fun x h => rk x ((nd.range_l I Z ran rank).2 x h)⟩,?_⟩
  intro ξ ξt
  obtain_dep ⟨b,bc,hb⟩ := un ξ ξt
  have no : ¬ M.mem b ξ := fun h => KP.mem_irrefl_d k b ((o.mem (sub b bc)).transitive ξ hb b h)
  obtain_dep ⟨i,a,ir,ia,_,cut⟩ := oc_nondecreasing_first_l I Z nd ran (o.mem ξt) ⟨b,bc,no⟩
  refine ⟨i,a,rk i ir,fn.output_mem_of_pairMember ia,read i a ia,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨yc,yx⟩
    obtain_dep ⟨j,jy⟩ := (ran y).mp yc
    exact ⟨j,(cut j y jy).mpr yx,read j y jy⟩
  · rintro ⟨j,ji,hy⟩
    obtain_dep ⟨z,_,jz⟩ := fn.2.2 j (ord.transitive i ir j ji)
    obtain rfl := Z.1.eq_of_same_members y z fun x => (hy x).trans (read j z jz x).symm
    exact ⟨(ran y).mpr ⟨j,jz⟩,(cut j y jz).mp ji⟩

end YesMetaZFC.SetTheory.Ideal
