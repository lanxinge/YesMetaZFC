import YesMetaZFC.SetTheory.Ideal.ClubMultiples
import YesMetaZFC.SetTheory.Card.Properties.SuccessorBound

/-! # 极限基数下方的基数区间

给定非零基数 δ < ν，以零和 [δ,ν) 中的全部基数为端点。
每个区间的右端点也是其序型，每个积点都是严格大于 δ 的极限基数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω δ κ ν γ a b r S z : M.Domain}
local_alias "k" => ZF.modelsKP Z
include Z

/-- 不可数基数去掉一个有界初段，剩余部分的序型不变。 -/
theoremₛ ot_uncountable_tail_l (hw : M.IsOmega ω) (un : M.IsUncountableCardinal I ω ν)
    (an : M.mem a ν) : ∃ f, Ot_reindex_d I ν a ν f := by
  have o := un.1.1
  obtain_dep ⟨b,sum,_⟩ := ZF.ordinalAddition_existsUnique Z I a o
  rcases ZF.ordinalAddition_right_eq_or_mem Z I (o.mem an) o sum with eq | nb
  · exact ot_addition_tail_l Z I (o.mem an) o (eq.symm ▸ sum)
  rcases (ZF.ordinalAddition_mem_iff Z I o sum).mp nb with na | ⟨i,hin,ni⟩
  · exact (KP.mem_irrefl_d k ν (o.transitive a an ν na)).elim
  · exact (KP.mem_irrefl_d k ν (ZF.ordinal_add_mem_l I Z hw un an hin ni)).elim

/-- 严格大于 δ 的基数是极限基数，或是某个不小于 δ 的基数的后继。 -/
theoremₛ ZF.cardinal_cases_above_l (wd : M.mem ω δ) (cd : M.IsCardinal I δ)
    (dn : M.mem δ ν) (cn : M.IsCardinal I ν) :
    M.IsLimitCardinal I ν ∨ ∃ κ, M.MemberSubset δ κ ∧ M.mem κ ν ∧
      M.IsCardinal I κ ∧ M.IsHartogsNumber I ν κ := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  apply Classical.byContradiction
  intro bad
  refine no ⟨cn,fun a an => ?_⟩
  obtain_dep ⟨κ,kn,inf,ak,dk⟩ := ZF.common_cardinal_l I Z cn.1 (cn.1.transitive δ dn ω wd) an dn
  have sub : M.MemberSubset δ κ := by
    rcases cn.1.compare_eq_l Z.1 dn kn with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact inf.1.1.transitive δ lt
    · exact (ZF.cardinal_not_le_member_l I Z cd gt dk).elim
  obtain_dep ⟨b,next⟩ := ZF.exists_hartogsNumber Z I κ
  have bn := next.le_card_l I Z cn kn
  rcases KP.ordinal_trichotomy_l k next.1 cn.1 with eq | lt | gt
  · exact (bad ⟨κ,sub,kn,inf.1,eq ▸ next⟩).elim
  · exact ⟨b,lt,next.isCardinal Z I,(next.2 a (cn.1.mem an)).mpr ak⟩
  · exact (KP.mem_irrefl_d k ν (bn _ gt)).elim

namespace Ideal

set_predicate Oc_cardinal_grid_d / oc_cardinal_grid_m (δ ν S) in M using I :=
  ⟪∀ a, a ∈ S ↔ a ∈ ν ∧ ((∀ x, x ∉ a) ∨ (δ ⊆ a ∧ Formula.satisfies_isCardinal_iff(a)))⟫

theoremₛ Oc_cardinal_grid_d.acc_l (grid : Oc_cardinal_grid_d I δ ν S)
    (od : M.IsOrdinal δ) (o : M.IsOrdinal γ) (acc : Oc_acc_d S γ) :
    M.mem δ γ ∧ M.IsLimitCardinal I γ := by
  have above a (ag : M.mem a γ) :
      ∃ b, M.mem b γ ∧ M.MemberSubset δ b ∧ M.IsCardinal I b ∧ M.mem a b := by
    obtain_dep ⟨b,bg,ab,bs⟩ := acc.2 a ag
    have bc := ((grid b).mp bs).2.resolve_left (fun e => e a ab)
    exact ⟨b,bg,bc.1,bc.2,ab⟩
  obtain_dep ⟨x,xg,_⟩ := acc.1
  obtain_dep ⟨b,bg,db,cb,_⟩ := above x xg
  have dg := KP.ordinal_mem_transitive_of_subset_l k od cb.1 db o.transitive bg
  refine ⟨dg,⟨o,?_⟩,fun a ag => ?_⟩
  · intro a ag eq
    obtain_dep ⟨_,bij⟩ := eq.symm Z I
    obtain_dep ⟨r,rg,_,cr,ar⟩ := above a ag
    obtainₛ _,inc := ⟪r ↪ γ⟫ using I via o.transitive r rg
    exact ZF.cardinal_not_le_member_l I Z cr ar (ZF.exists_compositionInjection Z I inc bij.1)
  · obtain_dep ⟨r,rg,_,cr,ar⟩ := above a ag
    exact ⟨r,rg,cr,ar⟩

theoremₛ oc_cardinal_club_l (od : M.IsOrdinal δ) (dn : M.mem δ ν)
    (lim : M.IsLimitCardinal I ν) :
    ∃ S, Oc_cardinal_grid_d I δ ν S ∧ Oc_club_d ν S ∧ (∃ z, M.mem z S ∧ ∀ x, ¬ M.mem x z) := by
  obtainₛ S,grid := ⟪a ∈ ν | (∀ x, x ∉ a) ∨ (δ ⊆ a ∧ Formula.satisfies_isCardinal_iff(a))⟫ using I
  have o := lim.1.1
  refine ⟨S,grid,⟨⟨fun _ h => ((grid _).mp h).1,?_⟩,?_⟩,?_⟩
  · intro γ gn acc
    obtain ⟨dg,lc⟩ := Oc_cardinal_grid_d.acc_l I Z grid od (o.mem gn) acc
    exact (grid γ).mpr ⟨gn,.inr ⟨lc.1.1.transitive δ dg,lc.1⟩⟩
  · intro x xn
    have exists' : ∃ a, M.mem a ν ∧ M.mem x a ∧ M.MemberSubset δ a ∧ M.IsCardinal I a := by
      rcases o.compare_eq_l Z.1 dn xn with eq | dx | xd
      · obtain_dep ⟨a,an,ca,xa⟩ := lim.2 x xn
        exact ⟨a,an,xa,ca.1.transitive δ (eq.symm ▸ xa),ca⟩
      · obtain_dep ⟨a,an,ca,xa⟩ := lim.2 x xn
        exact ⟨a,an,xa,ca.1.transitive δ (ca.1.transitive x xa δ dx),ca⟩
      · obtain_dep ⟨a,an,ca,da⟩ := lim.2 δ dn
        exact ⟨a,an,ca.1.transitive δ da x xd,ca.1.transitive δ da,ca⟩
    obtain_dep ⟨a,an,xa,da,ca⟩ := exists'
    exact ⟨a,(grid a).mpr ⟨an,.inr ⟨da,ca⟩⟩,xa⟩
  · obtainₛ z,zero := ⟪∅[M]⟫
    have zn : M.mem z ν := by
      rcases KP.ordinal_trichotomy_l k (Structure.IsOrdinal.of_no_members zero) o with eq | lt | gt
      · exact (zero δ (eq.symm ▸ dn)).elim
      · exact lt
      · exact (zero _ gt).elim
    exact ⟨z,(grid z).mpr ⟨zn,.inl zero⟩,zero⟩

end Ideal

end YesMetaZFC.SetTheory
