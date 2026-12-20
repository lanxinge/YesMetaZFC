import YesMetaZFC.SetTheory.FinitaryHigh
import YesMetaZFC.SetTheory.Card.RegularSmallUnion

/-! # 不可数正则基数以下的闭包链

用 μ 以下的一个无限基数记录每个小集合的大小界。各阶段的界允许不同。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω μ X A B T D K R i : M.Domain}

set_predicate Fc_below_d / fc_below_m (ω μ A) in M using I :=
  ⟪∃ ν ∈ μ, Formula.satisfies_isInfiniteCardinal_iff(ω,ν) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,ν)⟫

section
variable (Z : M.Models ZF)
include Z

theoremₛ fc_below_l (om : M.IsOrdinal μ) (wm : M.mem ω μ) {a}
    (am : M.mem a μ) (size : M.CardinalLessOrEqual I A a) : Fc_below_d I ω μ A := by
  obtain_dep ⟨ν,vm,inf,⟨f,inj⟩,_⟩ := ZF.common_cardinal_l I Z om wm am am
  obtain_dep ⟨g,inc⟩ := size
  exact ⟨ν,vm,inf,ZF.exists_compositionInjection Z I inc inj⟩

theoremₛ Fc_below_d.subset_l (size : Fc_below_d I ω μ A) (sub : M.MemberSubset B A) :
    Fc_below_d I ω μ B := by
  obtain_dep ⟨ν,vm,inf,f,inj⟩ := size
  obtainₛ _,inc := ⟪B ↪ A⟫ using I via sub
  exact ⟨ν,vm,inf,ZF.exists_compositionInjection Z I inc inj⟩

theoremₛ Fc_below_d.bound_l (om) (size) : M.CardinalLessOrEqual I A μ := by
  obtain_dep ⟨ν,vm,_,f,inj⟩ := size
  obtainₛ _,inc := ⟪ν ↪ μ⟫ using I via (om.transitive ν vm)
  exact ZF.exists_compositionInjection Z I inj inc

theoremₛ Fc_below_d.union_l {U} (hw : M.IsOmega ω) (om wm) (size)
    (sb : Fc_below_d I ω μ B) (un : ∀ x, M.mem x U ↔ M.mem x A ∨ M.mem x B) :
    Fc_below_d I ω μ U := by
  obtain_dep ⟨a,am,_,f,fi⟩ := size
  obtain_dep ⟨b,bm,_,g,gi⟩ := sb
  obtain_dep ⟨ν,vm,inf,⟨p,pi⟩,q,qi⟩ := ZF.common_cardinal_l I Z om wm am bm
  exact ⟨ν,vm,inf,ZF.infinite_union_two_l I Z hw inf (ZF.exists_compositionInjection Z I fi pi)
    (ZF.exists_compositionInjection Z I gi qi) un⟩

theoremₛ Fc_below_d.insert_l {x U} (hw size)
    (add : ∀ y, M.mem y U ↔ M.mem y A ∨ y = x) : Fc_below_d I ω μ U := by
  obtain_dep ⟨ν,vm,inf,small⟩ := size
  exact ⟨ν,vm,inf,ZF.infinite_insert_l I Z hw inf small add⟩

/-- 严格递增的下标无需对应严格增大的集合。非空递增链的并仍对同一组有限元运算闭合。 -/
theoremₛ ZF.fc_chain_closed_l {θ L U} (hw) (ot : M.IsOrdinal θ) (ne : ∃ i, M.mem i θ)
    (seq : M.IsSequenceOfLength I R θ) (ran : M.IsRangeOf I L R) (union : M.IsUnionOf U L)
    (inc : ∀ ⦃i j B Y⦄, M.mem i j → M.PairMember I i B R → M.PairMember I j Y R → M.MemberSubset B Y)
    (closed : ∀ ⦃i B⦄, M.PairMember I i B R → Fc_closed_d I ω T K B) : Fc_closed_d I ω T K U := by
  obtain_dep ⟨i,it⟩ := ne
  obtain_dep ⟨B,ib⟩ := (seq.2.2 i).mp it
  refine ZF.fc_directed_union_l I Z hw ⟨B,(ran B).mpr ⟨i,ib⟩⟩ union ?_ ?_
  · intro A D al dl
    obtain_dep ⟨a,aa⟩ := (ran A).mp al
    obtain_dep ⟨d,dd⟩ := (ran D).mp dl
    rcases ot.compare_eq_l Z.1 ((seq.2.2 a).mpr ⟨A,aa⟩) ((seq.2.2 d).mpr ⟨D,dd⟩) with rfl | lt | gt
    · obtain rfl := seq.2.1.2 _ _ _ aa dd
      exact ⟨_,al,fun _ h => h,fun _ h => h⟩
    · exact ⟨D,dl,inc lt aa dd,fun _ h => h⟩
    · exact ⟨A,al,fun _ h => h,inc gt dd aa⟩
  · intro Y yl
    obtain_dep ⟨_,iy⟩ := (ran Y).mp yl
    exact closed iy

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
include C hw wm reg

theoremₛ ZFC.fc_small_union_l {U} (size : Fc_below_d I ω μ A) (un : M.IsUnionOf U A)
    (row : ∀ B, M.mem B A → Fc_below_d I ω μ B) : Fc_below_d I ω μ U := by
  obtain_dep ⟨a,am,_,sm⟩ := size
  obtain_dep ⟨b,bm,low⟩ := ZFC.regular_small_union_l I C hw wm reg am sm un (by
    intro B ba
    obtain_dep ⟨v,vm,_,small⟩ := row B ba
    exact ⟨v,vm,small⟩)
  exact fc_below_l I Z reg.isCardinal.1 wm bm low

/-- 小于 μ 的任一前缀都有一个小并，且逐点等于此前已出现的元素。 -/
theoremₛ ZFC.fc_small_prefix_l (im : M.mem i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ ⦃j B⦄, M.PairMember I j B R → M.MemberSubset B X ∧ Fc_below_d I ω μ B) :
    ∃ L U, M.IsRangeOf I L R ∧ M.IsUnionOf U L ∧ M.MemberSubset U X ∧
      Fc_below_d I ω μ U ∧ ∀ x, M.mem x U ↔ Fc_seen_d I R x := by
  obtainₛ L,ran := ⟪ranₛ(R)⟫ via seq.2
  obtainₛ U,un := ⟪⋃ L⟫
  have om := reg.isCardinal.1
  have fn : M.IsSetFunctionFromTo I R i L := ⟨seq.2.1,seq.2.2,fun j ji =>
    ((seq.2.2 j).mp ji).imp fun B jb => ⟨(ran B).mpr ⟨j,jb⟩,jb⟩⟩
  have sm := ZF.range_size_l I Z (om.mem im)
    (ZF.exists_inclusionInjection Z I (source := i) (fun _ h => h)) fn ran
  have low := fc_below_l I Z om wm im sm
  have inL B (bl : M.mem B L) := ((ran B).mp bl).elim fun _ jb => rows jb
  refine ⟨L,U,ran,un,?_,ZFC.fc_small_union_l I C hw wm reg low un (fun B bl => (inL B bl).2),?_⟩
  · intro x xu
    obtain_dep ⟨B,bl,xb⟩ := (un x).mp xu
    exact (inL B bl).1 x xb
  · intro x
    refine (un x).trans ⟨?_,?_⟩
    · rintro ⟨B,bl,xb⟩
      balance via [ran]
    · rintro ⟨j,B,jb,xb⟩
      exact ⟨B,(ran B).mpr ⟨j,jb⟩,xb⟩

omit reg wm in
theoremₛ ZFC.fc_small_hull_l (fn : M.IsSetFunctionFromTo I K D X)
    (tm : M.CardinalLessOrEqual I T ω) (sub : M.MemberSubset A X) (size) :
    ∃ H, M.MemberSubset A H ∧ M.MemberSubset H X ∧ Fc_below_d I ω μ H ∧ Fc_closed_d I ω T K H := by
  obtain_dep ⟨ν,vm,inf,sm⟩ := size
  obtain_dep ⟨_,_,H,_,_,_,_,_,h⟩ := ZF.fc_hull_chain_l I Z hw (T := T) fn sub
  have low := ZFC.fc_hull_bound_l I C hw inf fn (by
    obtain_dep ⟨_,t⟩ := tm
    obtain_dep ⟨_,w⟩ := inf.2
    exact ZF.exists_compositionInjection Z I t w) sm h
  exact ⟨H,h.1,h.2.1,⟨ν,vm,inf,low⟩,h.2.2.1⟩

end YesMetaZFC.SetTheory
