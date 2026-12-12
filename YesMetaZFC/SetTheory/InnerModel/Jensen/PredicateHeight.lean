import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank
import YesMetaZFC.SetTheory.CumulativeOrdinalHeight
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal
import YesMetaZFC.SetTheory.Ord.Natural

/-! # 相对 Jensen 层的精确序数高度

宏索引为 a 的层位于 V_(ω·a) 内，并包含其中的全部序数。后继步先在新层
分离旧层的序数截面，再对内部自然数归纳取尽它的有限后继。极限步比较两条并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 层内集合的序数截面仍属于该层。 -/
theorem ja_ordinal_part_l (Z : M.Models ZF) {A a X B : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d A a X) (bX : M.mem B X) :
    ∃ δ, M.mem δ X ∧ ∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x := by
  let k := ZF.modelsKP Z
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  obtain_dep ⟨δ, hδ, read⟩ := ja_separation_l Z oa hX bX φ ρ (fun i => i.elim0)
  exact ⟨δ, hδ, fun x => (read x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l k _ _)⟩

private theorem rd_oa_finite_mem_l (Z : M.Models ZF) {ω X δ n x : M.Domain}
    (hw : M.IsOmega ω) (cl : Rd_closed_d X) (hδ : M.mem δ X) (hn : M.mem n ω)
    (hx : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) x δ n) : M.mem x X := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
    (Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1)) (.mem .newest (.bound 3))) }
  let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => X), fun _ => δ⟩
  have sat j : φ.denote ρ j ↔ ∀ y, M.IsOrdinalAddition I y δ j → M.mem y X := by
    simp only [φ, schema_read, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isOrdinalAddition_iff I Z.1, Formula.satisfies_mem_iff]
    rfl
  have all : ∀ j, M.mem j ω → φ.denote ρ j := by
    apply hw.induction _ (ZF.separation_exists_d Z φ ρ ω)
    · intro e he
      exact (sat e).mpr (fun y hy => ((ZF.ordinalAddition_zero_iff Z I he).mp hy).symm ▸ hδ)
    · intro j hj ih s hs
      apply (sat s).mpr
      intro y hy
      obtain_dep ⟨v, hv, succ⟩ := (ZF.ordinalAddition_successor_iff Z I (hw.members_areOrdinals k j hj) hs).mp hy
      balance [rd_succ_closed_l, ((sat j).mp ih v hv)]
  exact (sat n).mp (all n hn) x hx

variable (k : M.Models KP) in
private set_predicate Ra_height_step_d / ra_height_step_m (ω A a) in M using k, k.1, (kp_pair_l k) :=
  ⟪KP.ord0_sat_l(a) → ∀ δ X V, Formula.satisfies_isOrdinalMultiplication_iff(δ, ω, a) →
    Ja_value_d(A, a, X) → V_d(δ, V) → X ⊆ V ∧ δ ⊆ X⟫

theorem ja_rank_bound_l (Z : M.Models ZF) {ω A a δ X V : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (m : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω a)
    (hX : Ja_value_d A a X) (hV : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) :
    M.MemberSubset X V ∧ M.MemberSubset δ X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have ow := hw.isOrdinal k
  let φ : UnarySchema 2 := { code := closedₛ ra_height_step_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => ω), fun _ => A⟩
  have sat b : φ.denote ρ b ↔ M.IsOrdinal b → ∀ δ Y V,
      M.IsOrdinalMultiplication I δ ω b → Ja_value_d A b Y → V_d I δ V → M.MemberSubset Y V ∧ M.MemberSubset δ Y := by
    simp only [φ, schema_read, ra_height_step_sat_l k]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa δ X V m hX hV
  intro b ih
  apply (sat b).mpr
  intro ob ξ Y U mult hY hU
  rcases ob.classify k.1 with empty | ⟨c, oc, succ⟩ | lim
  · exact ⟨fun x hx => (ja_zero_l K empty hY x hx).elim,
      fun x hx => (((ZF.ordinalMultiplication_zero_iff Z I ow empty).mp mult) x hx).elim⟩
  · obtain_dep ⟨η, prod, add⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow oc succ).mp mult
    have oe := ZF.ordinalMultiplication_isOrdinal Z I ow oc prod
    have limit := (ZF.ordinalAddition_isNormalOrdinalFunction Z I oe).limit_value (hw.isLimitOrdinal k) add
    obtain_dep ⟨e, he, ew⟩ := hw.1.1
    have ηξ : M.mem η ξ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
      (.inr ⟨e, ew, (ZF.ordinalAddition_zero_iff Z I he).mpr rfl⟩)
    obtain ⟨W, hW⟩ := ZF.v_exists_l I Z oe
    obtain ⟨B, hB⟩ := ja_value_exists_l K A c
    have h := (sat c).mp (ih c succ.predecessor_mem) oc η B W prod hB hW
    have step := ja_successor_l K oc succ hB hY
    have bU : M.mem B U := (ZF.v_unfold_l I Z hU B).mpr ⟨η, W, ηξ, hW, h.1⟩
    have closed : Ra_closed_d A U := ⟨rd_v_limit_closed_l Z limit hU,
      fun x hx y cut => v_subset_mem_l I hU hx (fun t ht => (cut.1 t ht).1)⟩
    have top := ja_step_le_l K (v_transitive_l I hU B bU) bU closed step
    have old := ja_step_spec_l K step
    obtain_dep ⟨D, dY, cut⟩ := ja_ordinal_part_l Z ob hY old.2.2
    have fix : D = η := Z.1.eq_of_same_members D η fun x =>
      ⟨fun hx => KP.v_ordinal_height_l k hW ((cut x).mp hx).2 (h.1 x ((cut x).mp hx).1),
        fun hx => (cut x).mpr ⟨h.2 x hx, oe.mem hx⟩⟩
    refine ⟨top, fun x hx => ?_⟩
    rcases (ZF.ordinalAddition_mem_iff Z I ow add).mp hx with lower | ⟨n, nw, xn⟩
    · exact old.2.1 x (h.2 x lower)
    · exact rd_oa_finite_mem_l Z hw old.1.1 (fix ▸ dY) nw xn
  · obtain_dep ⟨T, ht, union⟩ := (ZF.ordinalMultiplication_limit_iff Z I ow lim).mp mult
    constructor
    · intro x hx
      obtain_dep ⟨c, cb, B, hB, xb⟩ := (ja_limit_l K lim hY x).mp hx
      have oc := ob.mem cb
      obtain_dep ⟨η, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oc
      obtain ⟨W, hW⟩ := ZF.v_exists_l I Z (ZF.ordinalMultiplication_isOrdinal Z I ow oc mul)
      have h := (sat c).mp (ih c cb) oc η B W mul hB hW
      have inT := (ht η).mpr ⟨c, cb, mul⟩
      exact ZF.v_mono_l I Z hW hU (fun y hy => (union y).mpr ⟨η, inT, hy⟩) x (h.1 x xb)
    · intro x hx
      obtain_dep ⟨η, ηT, xη⟩ := (union x).mp hx
      obtain_dep ⟨c, cb, mul⟩ := (ht η).mp ηT
      have oc := ob.mem cb
      obtain ⟨W, hW⟩ := ZF.v_exists_l I Z (ZF.ordinalMultiplication_isOrdinal Z I ow oc mul)
      obtain ⟨B, hB⟩ := ja_value_exists_l K A c
      have h := (sat c).mp (ih c cb) oc η B W mul hB hW
      exact (ja_limit_l K lim hY x).mpr ⟨c, cb, B, hB, h.2 x xη⟩

variable (k : M.Models KP) in
set_predicate Ra_height_d / ra_height_m (δ X) in M using k :=
  ⟪∀ x, x ∈ δ ↔ x ∈ X ∧ KP.ord0_sat_l(x)⟫

/-- 第 a 个宏层按序数高度写作 J_(ω·a)。 -/
theorem ja_height_l (Z : M.Models ZF) {ω A a δ X : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (m : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω a)
    (hX : Ja_value_d A a X) : Ra_height_d δ X := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have od := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) oa m
  obtain ⟨V, hV⟩ := ZF.v_exists_l I Z od
  have h := ja_rank_bound_l Z hw oa m hX hV
  exact fun x => ⟨fun hx => ⟨h.2 x hx, od.mem hx⟩, fun ⟨hx, ox⟩ => KP.v_ordinal_height_l k hV ox (h.1 x hx)⟩

/-- 序数截面的包含反映相对 Jensen 层的宏索引顺序。 -/
theorem ja_index_le_of_ordinals_l (Z : M.Models ZF) {ω A a X B b Y : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (hX : Ja_value_d A a X) (hY : Ja_value_d B b Y)
    (ord : ∀ x, M.mem x X → M.IsOrdinal x → M.mem x Y) : M.MemberSubset a b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | ab | ba
  · exact fun _ h => h
  · exact ob.transitive a ab
  · obtain_dep ⟨ξ,mx,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
    obtain_dep ⟨η,my,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
    obtain_dep ⟨e,_,ew⟩ := hw.1.1
    have h := ZF.ordinalMultiplication_isIncreasingOnOrdinals Z I (hw.isOrdinal k) ⟨e,ew⟩ b a ob oa ba η ξ my mx
    have ⟨hx,ox⟩ := (ja_height_l Z hw oa mx hX η).mp h
    exact (KP.mem_irrefl_d k η ((ja_height_l Z hw ob my hY η).mpr ⟨ord η hx ox,ox⟩)).elim

/-- 一个非零极限序数的 ω 除法没有余项，因此确实是某个宏层的高度。 -/
theorem ja_height_exists_l (Z : M.Models ZF) {ω A δ : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) :
    ∃ a X, M.IsOrdinal a ∧ M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω a ∧
      Ja_value_d A a X ∧ Ra_height_d δ X := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have ow := hw.isOrdinal k
  obtain ⟨e, _, ew⟩ := hw.1.1
  obtain_dep ⟨a, n, ⟨oa, nw, b, mul, add⟩, _⟩ := ZF.ordinalDivision_existsUnique_pair Z I lim.1 ow ⟨e, ew⟩
  have empty : ∀ x, ¬ M.mem x n := by
    intro x hx
    obtain_dep ⟨j, jw, succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ⟨x, hx⟩
    obtain_dep ⟨c, _, sc⟩ := (ZF.ordinalAddition_successor_iff Z I (ow.mem jw) succ).mp add
    obtain_dep ⟨d, hd, cd⟩ := lim.2.2 c sc.predecessor_mem
    rcases (sc d).mp hd with dc | eq
    · exact KP.mem_irrefl_d k c ((lim.1.mem sc.predecessor_mem).transitive d dc c cd)
    · exact KP.mem_irrefl_d k c (Z.1.eq_of_same_members d c eq ▸ cd)
  have eq := (ZF.ordinalAddition_zero_iff Z I empty).mp add
  subst b
  obtain ⟨X, hx⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A a
  exact ⟨a, X, oa, mul, hx, ja_height_l Z hw oa mul hx⟩

end YesMetaZFC.SetTheory.InnerModel
