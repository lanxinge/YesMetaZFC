import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainLimit
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 连续扩壳表的内部成员归纳

归纳性质是一条实际一阶公式：当前壳良好且包含全部此前壳。后继读取
真实扩壳选择图，极限使用实际限制图、值域和正则小并，不假定各阶段已经良好。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Mc_stage_d / mc_stage_m (ω κ c H R V B C i) in M using I :=
  ⟪∀ X, Formula.satisfies_orderedPairMem_iff(i, X, C) → mc_hull_sat_l(ω, κ, c, H, R, V, B, X) ∧
    (∀ j Y, j ∈ i → Formula.satisfies_orderedPairMem_iff(j, Y, C) → Y ⊆ X)⟫

/-- 连续表的全部阶段由内部归纳证明良好；极限大小界来自正则性。 -/
theorem mc_chain_invariant_l (hZFC : M.Models ZFC) {ω κ c H R V B P C : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsRegularCardinal I κ) (hωκ : M.mem ω κ)
    (model : Smdl_d I c H R) (base : Mc_hull_d I ω κ c H R V B B)
    (fn : M.IsSetFunctionFromTo I C κ P)
    (first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → M.PairMember I o B C)
    (next : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C →
      Mc_next_d I ω κ c H R V B X Y)
    (limit : ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X C →
      ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y C ∧ M.mem x Y) :
    ∀ i, M.mem i κ → Mc_stage_d I ω κ c H R V B C i := by
  let hZF := ZFC.models_zf_l hZFC
  let φ : UnarySchema 8 := {
    code := closedₛ .imp (.mem .newest (.bound 7))
      (mc_stage_m (𝒞 := 𝒞) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 8 := ⟨Fin.cases C (Fin.cases B (Fin.cases V (Fin.cases R
    (Fin.cases H (Fin.cases c (Fin.cases κ (fun _ => ω))))))), fun _ => H⟩
  have sat i : φ.denote ρ i ↔ (M.mem i κ → Mc_stage_d I ω κ c H R V B C i) := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, mc_stage_sat_l I hZF.1]
    rfl
  intro i hi
  apply (sat i).mp ((ZF.mem_ind_l M hZF I) φ ρ ?_ i) hi
  intro j ih
  apply (sat j).mpr
  intro hj X hjX
  have jo := hκ.isCardinal.1.mem hj
  have earlier k (hk : M.mem k j) : Mc_stage_d I ω κ c H R V B C k :=
    (sat k).mp (ih k hk) (hκ.isCardinal.1.transitive j hj k hk)
  rcases jo.classify hZF.1 with empty | ⟨k, _, succ⟩ | lim
  · have eq := fn.1.2 j B X (first j empty hj) hjX
    exact ⟨eq ▸ base, fun k _ hk => (empty k hk).elim⟩
  · have hk := succ.predecessor_mem
    obtain ⟨Y, _, hkY⟩ := fn.2.2 k (hκ.isCardinal.1.transitive j hj k hk)
    have state := earlier k hk Y hkY
    have step : Mc_hull_d I ω κ c H R V B X ∧ Mc_growth_d κ Y X :=
      (next k j Y X succ hkY hjX).elim And.right (fun h => (h.1 state.1).elim)
    refine ⟨step.1, fun l Z hl hlZ => ?_⟩
    rcases (succ l).mp hl with hlk | eq
    · exact fun x hx => step.2.1 x (state.2 l Z hlk hlZ x hx)
    · have eq := hZF.1.eq_of_same_members l k eq
      have ez := fn.1.2 k Z Y (eq ▸ hlZ) hkY
      exact ez.symm ▸ step.2.1
  · obtain ⟨f, cut⟩ := ZF.exists_restriction hZF I C j
    have ff := cut.isSetFunctionFromTo fn (hκ.isCardinal.1.transitive j hj)
    obtain ⟨D, range⟩ := ZF.exists_range_of_setFunction hZF I ff.1 ff.2.1
    have source Y (hy : M.mem Y D) : ∃ k, M.mem k j ∧ M.PairMember I k Y C := by
      obtain ⟨k, hkY⟩ := (range Y).mp hy
      exact ⟨k, (cut.2 k Y).mp hkY⟩
    have stages Y (hy : M.mem Y D) : Mc_hull_d I ω κ c H R V B Y := by
      obtain ⟨k, hk, hkY⟩ := source Y hy
      exact (earlier k hk Y hkY).1
    have union : M.IsUnionOf X D := fun x => (limit j X lim hjX x).trans
      ⟨fun ⟨k, Y, hk, hkY, hxY⟩ => ⟨Y, (range Y).mpr ⟨k, (cut.2 k Y).mpr ⟨hk, hkY⟩⟩, hxY⟩,
        fun ⟨Y, hy, hxY⟩ => (source Y hy).elim fun k hk => ⟨k, Y, hk.1, hk.2, hxY⟩⟩
    obtain ⟨k, hk⟩ := lim.2.1
    obtain ⟨Y₀, _, hkY₀⟩ := ff.2.2 k hk
    have hYD := (range Y₀).mpr ⟨k, hkY₀⟩
    have directed Y Z (hy : M.mem Y D) (hz : M.mem Z D) :
        ∃ W, M.mem W D ∧ M.MemberSubset Y W ∧ M.MemberSubset Z W := by
      obtain ⟨k, hk, hkY⟩ := source Y hy
      obtain ⟨l, hl, hlZ⟩ := source Z hz
      rcases jo.wellOrder.linear.compare k hk l hl with eq | kl | lk
      · have eq := hZF.1.eq_of_same_members k l eq
        have eq := fn.1.2 l Y Z (eq ▸ hkY) hlZ
        exact ⟨Z, hz, eq ▸ (fun _ h => h), fun _ h => h⟩
      · exact ⟨Z, hz, (earlier l hl Z hlZ).2 k Y kl hkY, fun _ h => h⟩
      · exact ⟨Y, hy, fun _ h => h, (earlier k hk Y hkY).2 l Z lk hlZ⟩
    have fD : M.IsSetFunctionFromTo I f j D := ⟨ff.1, ff.2.1, fun k hk =>
      (ff.2.2 k hk).imp fun Y hy => ⟨(range Y).mpr ⟨k, hy.2⟩, hy.2⟩⟩
    obtain ⟨id, hid⟩ := ZF.exists_identityBijection hZF I j
    have small := ZF.ordinal_image_bound_l I hZF jo ⟨id, hid.1⟩ fD
      (fun Y hy => ((range Y).mp hy).imp fun k hk => ⟨ff.input_mem_of_pairMember hk, hk⟩)
    refine ⟨mc_hull_union_l I hZFC hω hκ hωκ model ⟨Y₀, hYD⟩ union directed stages hj small, ?_⟩
    exact fun k Y hk hkY x hx => (limit j X lim hjX x).mpr ⟨k, Y, hk, hkY, hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
