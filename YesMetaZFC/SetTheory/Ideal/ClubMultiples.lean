import YesMetaZFC.SetTheory.Ideal.ClubBlocks
import YesMetaZFC.SetTheory.Ord.AdditionTail
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal

/-! # 由序数倍数给出的等长区间

不可数基数 ν 以下的两个序数相加仍小于 ν。故对任意 0 < κ < ν，
κ 的倍数在 ν 中构成含零的 club，相邻两点之间的半开区间恰有序型 κ。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω κ ν a b c i j r S x : M.Domain}
local_alias "k" => ZF.modelsKP Z
include Z

theoremₛ ZF.ordinal_add_mem_l (hw : M.IsOmega ω) (un : M.IsUncountableCardinal I ω ν)
    (an : M.mem a ν) (bn : M.mem b ν) (s : M.IsOrdinalAddition I c a b) : M.mem c ν := by
  have o := un.1.1
  have oc := ZF.ordinalAddition_isOrdinal Z I (o.mem an) (o.mem bn) s
  obtain_dep ⟨μ,mn,inf,am,bm⟩ := ZF.common_cardinal_l I Z o un.2 an bn
  obtain_dep ⟨f,iso⟩ := ot_addition_tail_l Z I (o.mem an) (o.mem bn) s
  obtainₛ D,ran := ⟪ranₛ(f)⟫ via iso.inject.1
  have into : M.IsSetFunctionFromTo I f b D := ⟨iso.inject.1.1,iso.inject.1.2.1,fun i ib =>
    (iso.inject.1.2.2 i ib).imp fun x h => ⟨(ran x).mpr ⟨i,h.2⟩,h.2⟩⟩
  have dm := ZF.ordinal_image_bound_l I Z inf.1.1 bm into fun x xd =>
    ((ran x).mp xd).imp fun i h => ⟨iso.inject.1.input_mem_of_pairMember h,h⟩
  have ac : M.MemberSubset a c := fun x xa =>
    (ZF.ordinalAddition_mem_iff Z I (o.mem bn) s).mpr (.inl xa)
  have join : M.IsUnionOfTwo c a D := by
    intro x
    rw [ran,iso.range]
    refine ⟨fun xc => ?_,fun h => h.elim (ac x) And.left⟩
    rcases KP.ordinal_trichotomy_l k (oc.mem xc) (o.mem an) with eq | xa | ax
    · exact .inr ⟨xc,.inl eq.symm⟩
    · exact .inl xa
    · exact .inr ⟨xc,.inr ax⟩
  obtain_dep ⟨_,inj⟩ := ZF.infinite_union_two_l I Z hw inf am dm join
  have no (sub : M.MemberSubset ν c) : False := by
    obtainₛ _,inc := ⟪ν ↪ c⟫ using I via sub
    exact ZF.cardinal_not_le_member_l I Z un.1 mn (ZF.exists_compositionInjection Z I inc inj)
  rcases KP.ordinal_trichotomy_l k oc o with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (oc.transitive ν gt)).elim

namespace Ideal

set_predicate Oc_multiple_d / oc_multiple_m (κ a) in M using I :=
  ⟪∃ i, Formula.satisfies_isOrdinal_iff(i) ∧ Formula.satisfies_isOrdinalMultiplication_iff(a,κ,i)⟫

variable (hw : M.IsOmega ω) (un : M.IsUncountableCardinal I ω ν)
    (kn : M.mem κ ν) (ne : ∃ y, M.mem y κ)
include hw un kn ne

theoremₛ oc_multiple_next_l (read : ∀ a, M.mem a S ↔ M.mem a ν ∧ Oc_multiple_d I κ a)
    (as' : M.mem a S) :
    ∃ b, Oc_gap_top_d S a b ∧ M.IsOrdinalAddition I b a κ := by
  have o := un.1.1
  have ok := o.mem kn
  obtain_dep ⟨an,i,oi,ai⟩ := (read a).mp as'
  obtain_dep ⟨b,sum,_⟩ := ZF.ordinalAddition_existsUnique Z I a ok
  have bn := ZF.ordinal_add_mem_l I Z hw un an kn sum
  obtain_dep ⟨j,oj,sc⟩ := KP.ordinal_successor_l k oi
  have bj := (ZF.ordinalMultiplication_successor_iff Z I ok oi sc).mpr ⟨a,ai,sum⟩
  have inc := ZF.ordinalMultiplication_isIncreasingOnOrdinals Z I ok ne
  have ab := inc i j oi oj sc.predecessor_mem a b ai bj
  refine ⟨b,⟨(read b).mpr ⟨bn,j,oj,bj⟩,ab,?_⟩,sum⟩
  intro c cs ac
  obtain_dep ⟨cn,l,ol,lc⟩ := (read c).mp cs
  have il : M.mem i l := by
    rcases KP.ordinal_trichotomy_l k oi ol with eq | lt | gt
    · obtain_dep ⟨_,_,unique⟩ := ZF.ordinalMultiplication_existsUnique Z I κ ol
      have same := (unique a (eq ▸ ai)).trans (unique c lc).symm
      exact (KP.mem_irrefl_d k c (same ▸ ac)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k a ((o.mem an).transitive c (inc l i ol oi gt c a lc ai) a ac)).elim
  rcases KP.ordinal_trichotomy_l k oj ol with eq | lt | gt
  · obtain_dep ⟨_,_,unique⟩ := ZF.ordinalMultiplication_existsUnique Z I κ ol
    exact .inl ((unique b (eq ▸ bj)).trans (unique c lc).symm)
  · exact .inr (inc j l oj ol lt b c bj lc)
  · rcases (sc l).mp gt with li | same
    · exact (KP.mem_irrefl_d k i (oi.transitive l li i il)).elim
    · exact (KP.mem_irrefl_d k i (Z.1.eq_of_same_members l i same ▸ il)).elim

theoremₛ oc_multiple_club_l :
    ∃ S, Oc_club_d ν S ∧ (∃ z, M.mem z S ∧ ∀ i, ¬ M.mem i z) ∧
      ∀ a, M.mem a S → ∃ b f, Oc_gap_top_d S a b ∧ M.IsOrdinalAddition I b a κ ∧ Ot_reindex_d I b a κ f := by
  have o := un.1.1
  have ok := o.mem kn
  obtainₛ S,read := ⟪a ∈ ν | Oc_multiple_d(κ,a)⟫ using I
  have sub : M.MemberSubset S ν := fun _ h => ((read _).mp h).1
  have block x (xn : M.mem x ν) : ∃ a b, Oc_block_d S a b x := by
    obtain_dep ⟨i,r,⟨oi,rk,a,ai,xa⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair Z I (o.mem xn) ok ne
    have ax := ZF.ordinalAddition_left_eq_or_mem Z I (ok.mem rk) xa
    have an := ax.elim (fun e => e.symm ▸ xn) (o.transitive x xn a)
    have at' := (read a).mpr ⟨an,i,oi,ai⟩
    obtain_dep ⟨b,top,sum⟩ := oc_multiple_next_l I Z hw un kn ne read at'
    have xb := (ZF.ordinalAddition_mem_iff Z I ok sum).mpr (.inr ⟨r,rk,xa⟩)
    exact ⟨a,b,at',top,xb,ax⟩
  refine ⟨S,⟨⟨sub,?_⟩,?_⟩,?_,?_⟩
  · intro x xn acc
    obtain_dep ⟨a,b,as',top,xb,ax⟩ := block x xn
    rcases ax with eq | lt
    · exact eq ▸ as'
    obtain_dep ⟨y,yx,ay,ys⟩ := acc.2 a lt
    have by' := top.2.2 y ys ay
    have yb := (o.mem (sub b top.1)).transitive x xb y yx
    exact (KP.mem_irrefl_d k y (by'.elim (fun e => e ▸ yb)
      ((o.mem (sub y ys)).transitive b · y yb))).elim
  · intro x xn
    obtain_dep ⟨_,b,_,top,xb,_⟩ := block x xn
    exact ⟨b,top.1,xb⟩
  · obtain_dep ⟨z,zero,zw⟩ := hw.1.1
    exact ⟨z,(read z).mpr ⟨o.transitive ω un.2 z zw,z,Structure.IsOrdinal.of_no_members zero,
      (ZF.ordinalMultiplication_zero_iff Z I ok zero).mpr zero⟩,zero⟩
  · intro a as'
    obtain_dep ⟨b,top,sum⟩ := oc_multiple_next_l I Z hw un kn ne read as'
    obtain_dep ⟨f,iso⟩ := ot_addition_tail_l Z I (o.mem (sub a as')) ok sum
    exact ⟨b,f,top,sum,iso⟩

end Ideal
end YesMetaZFC.SetTheory
