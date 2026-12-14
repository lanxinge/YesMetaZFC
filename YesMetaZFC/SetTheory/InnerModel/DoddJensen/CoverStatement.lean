import YesMetaZFC.SetTheory.InnerModel.DoddJensen.Covering
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.CantorBernstein

/-! # 覆盖引理的等势表述和不带预设高度的最小反例

普通覆盖引理的输入是任意不可数序数集，不预先指定序数界或其基数。
以下只把这一全称结论的失败化到最小反例；不是覆盖引理本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ τ X : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_exact_cover_d / dj_exact_cover_m (ω X) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ Y, Dj_core_d(ω,Y) ∧ X ⊆ Y ∧ (∀ y ∈ Y, KP.ord0_sat_l(y)) ∧
    Formula.satisfies_equinumerous_iff(X,Y)⟫

variable (k : M.Models KP) in
set_predicate Dj_covers_d / dj_covers_m (ω) in M using k, k.1, (kp_pair_l k) :=
  ⟪∀ X, (∀ x ∈ X, KP.ord0_sat_l(x)) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) →
    Dj_exact_cover_d(ω,X)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ dj_ordinal_bound_l (ord : ∀ x, M.mem x X → M.IsOrdinal x) :
    ∃ a, M.IsOrdinal a ∧ M.MemberSubset X a := by
  obtainₛ b, un := ⟪⋃X⟫
  have ob := Structure.IsOrdinal.of_union k un ord
  obtain_dep ⟨a,oa,s⟩ := KP.ordinal_successor_l k ob
  exact ⟨a,oa,fun x hx => ordinal_down_l k (ord x hx) oa
    (fun y hy => (un y).mpr ⟨x,hx,hy⟩) s.predecessor_mem⟩

theoremₛ Dj_cover_d.exact_l {a} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (sub : M.MemberSubset X a) (size : M.CardinalLessOrEqual I μ X)
    (cover : Dj_cover_d k ω μ X) : Dj_exact_cover_d k ω X := by
  obtain_dep ⟨Y,cy,xy,ya,_,small⟩ := cover.shrink_l Z hw (dj_core_ordinal_l Z a oa) sub
  obtain_dep ⟨_,bound⟩ := size
  exact ⟨Y,cy,xy,fun _ hy => oa.mem (ya _ hy),ZF.equinumerous_of_cardinalLessOrEqual Z I
    (ZF.exists_inclusionInjection Z I xy) (ZF.exists_compositionInjection Z I small bound)⟩

/-- 最小反例的大小只有上界。将 μ 本身加入见证集才可应用只处理
不可数集的覆盖陈述，不对 X 的实际基数附加假设。 -/
theoremₛ Dj_failure_d.not_covers_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (wm : M.mem ω μ) (bad : Dj_failure_d k ω μ τ X) : ¬ Dj_covers_d k ω := by
  intro covers
  obtainₛ A, un := ⟪X ∪ μ⟫
  have ord : ∀ x, M.mem x A → M.IsOrdinal x := fun x hx =>
    ((un x).mp hx).elim (fun h => bad.ordinal.mem (bad.sub x h)) (fun h => inf.1.1.mem h)
  have small := ZF.infinite_union_two_l I Z hw inf bad.size
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) un
  obtainₛ _,inc := ⟪μ ↪ A⟫ using I via (fun x h => (un x).mpr (.inr h))
  have large : ¬ M.CardinalLessOrEqual I A ω := by
    rintro ⟨_,f⟩
    exact ZF.cardinal_not_le_member_l I Z inf.1 wm (ZF.exists_compositionInjection Z I inc f)
  obtain_dep ⟨Y,cy,sub,_,eq⟩ := covers A ord large
  obtain_dep ⟨_,back⟩ := eq.symm Z I
  obtain_dep ⟨_,sm⟩ := small
  exact bad.bad ⟨Y,cy,fun x h => sub x ((un x).mpr (.inl h)),
    ZF.exists_compositionInjection Z I back.1 sm⟩

section
variable (C : M.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

/-- 取原集的内部基数 μ 作为固定预算。在此预算下最小化反例高度；
最小反例的见证集本身不必就是原集。 -/
theoremₛ dj_minimal_counterexample_l (hw : M.IsOmega ω) (bad : ¬ Dj_covers_d l ω) :
    ∃ μ δ τ X, M.IsInfiniteCardinal J ω μ ∧ M.mem ω μ ∧
      M.IsHartogsNumber J δ μ ∧ Dj_failure_d l ω μ τ X := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro A ord large
  obtain_dep ⟨a,oa,sub⟩ := dj_ordinal_bound_l W ord
  obtain_dep ⟨μ,cm,eq⟩ := ZFC.cardinal_rep_l J C A
  obtain_dep ⟨_,inj⟩ := eq.symm W J
  have wm : M.mem ω μ := by
    rcases KP.ordinal_trichotomy_l l (hw.isOrdinal l) cm.1 with same | lt | gt
    · exact (large (same.symm ▸ (show M.CardinalLessOrEqual J A μ from ⟨_,inj.1⟩))).elim
    · exact lt
    obtainₛ _,inc := ⟪μ ↪ ω⟫ using J via ((hw.isOrdinal l).transitive μ gt)
    exact (large (ZF.exists_compositionInjection W J inj.1 inc)).elim
  have inf : M.IsInfiniteCardinal J ω μ :=
    ⟨cm,ZF.exists_inclusionInjection W J (cm.1.transitive ω wm)⟩
  obtain_dep ⟨δ,hd⟩ := ZF.exists_hartogsNumber W J μ
  obtain_dep ⟨_,back⟩ := eq
  apply Dj_cover_d.exact_l (μ := μ) W hw oa sub ⟨_,back.1⟩
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨τ,X,h⟩ := dj_first_failure_l W oa
    (show Dj_uncovered_d l ω μ a from ⟨A,sub,⟨_,inj.1⟩,fail⟩)
  exact none ⟨μ,δ,τ,X,inf,wm,hd,h⟩

theoremₛ dj_covers_iff_l (hw : M.IsOmega ω) :
    Dj_covers_d l ω ↔ ∀ μ δ τ X, M.IsInfiniteCardinal J ω μ → M.mem ω μ →
      M.IsHartogsNumber J δ μ → ¬ Dj_failure_d l ω μ τ X := by
  constructor
  · exact fun cov _ _ _ _ inf wm _ bad => bad.not_covers_l W hw inf wm cov
  intro no
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨μ,δ,τ,X,inf,wm,hd,bad⟩ := dj_minimal_counterexample_l C hw fail
  exact no μ δ τ X inf wm hd bad

end
end YesMetaZFC.SetTheory.InnerModel
