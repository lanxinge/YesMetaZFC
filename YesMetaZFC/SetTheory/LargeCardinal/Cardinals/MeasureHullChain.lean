import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainStep
import YesMetaZFC.SetTheory.Stationary.SupportProjection
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Notation
import YesMetaZFC.Tactic.ObtainDep

section _merged_0_MeasureHullChainSize
/-! # κ 步真实增长所产生的 κ 大序数迹

逐阶段从已证明存在的新点中形成实际选择图。后继壳包含关系使该图严格
递增，故它给出 κ 到最终序数迹的单射；反向包含给出所需真实双射。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

omit I in
theorem mc_succ_mem_l (hZF : M.Models ZF) {κ i j : M.Domain} (hκ : M.IsLimitOrdinal κ)
    (hi : M.mem i κ) (succ : M.SuccessorOf j i) : M.mem j κ := by
  obtain_dep ⟨l, hl, hil⟩ := hκ.2.2 i hi
  have hj := KP.successor_isOrdinal (ZF.modelsKP hZF) (hκ.1.mem hi) succ
  rcases hj.trichotomy hZF.1 (hκ.1.mem hl) (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) j l) with eq | lt | gt
  · exact (hZF.1.eq_of_same_members j l eq).symm ▸ hl
  · exact hκ.1.transitive l hl j lt
  · rcases (succ l).mp gt with hli | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) l ((hκ.1.mem hl).transitive i hil l hli)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) i ((hZF.1.eq_of_same_members l i eq) ▸ hil)).elim

set_predicate Mc_jump_d / mc_jump_m (κ C i α) in M using I :=
  ⟪∃ j, ∃ X, ∃ Y, ee_test_succ(j, i) ∧
    esp_pair(i, X, C) ∧ esp_pair(j, Y, C) ∧
    α ∈ κ ∧ α ∈ Y ∧ (∀ v, v ∈ X → v ∈ κ → v ∈ α)⟫

/-- 增长表的最终并在 κ 上具有真实等势图；不把无界性代替大小证明。 -/
theorem mc_trace_size_l (hZFC : M.Models ZFC) {κ P C N : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (fn : M.IsSetFunctionFromTo I C κ P)
    (mono : Cc_increasing_d I C)
    (growth : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → Mc_growth_d κ X Y)
    (union : Cc_union_d I C N) : ∃ q, Sp_inter_d κ N q ∧ M.Equinumerous I q κ := by
  let hZF := ZFC.models_zf_l hZFC
  let φ : BinarySchema 2 := { code := closedₛ mc_jump_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => κ), fun _ => κ⟩
  have sat i α : φ.denote ρ i α ↔ Mc_jump_d I κ C i α := readₛ mc_jump_sat_l I ..
  obtain_dep ⟨f, hf, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := κ) (Y := κ) (by
    intro i hi
    obtain_dep ⟨j, succ⟩ := KP.exists_successor (ZF.modelsKP hZF) i
    obtain_dep ⟨X, _, hiX⟩ := fn.2.2 i hi
    obtain_dep ⟨Y, _, hjY⟩ := fn.2.2 j (mc_succ_mem_l hZF hκ hi succ)
    obtain_dep ⟨_, α, hα, hαY, above⟩ := growth i j X Y succ hiX hjY
    exact ⟨α, hα, (sat i α).mpr ⟨j, X, Y, succ, hiX, hjY, hα, hαY, above⟩⟩)
  have increasing i j α β (hij : M.mem i j) (hiα : M.PairMember I i α f) (hjβ : M.PairMember I j β f) : M.mem α β := by
    obtain_dep ⟨k, X, Y, succ, _, hkY, hα, hαY, _⟩ := (sat i α).mp (select i α hiα)
    obtain_dep ⟨l, Z, W, _, hjZ, _, _, _, above⟩ := (sat j β).mp (select j β hjβ)
    have hαZ : M.mem α Z := by
      rcases hκ.1.wellOrder.linear.compare k (fn.input_mem_of_pairMember hkY)
          j (fn.input_mem_of_pairMember hjZ) with eq | lt | gt
      · have eq := hZF.1.eq_of_same_members k j eq
        exact fn.1.2 j Y Z (eq ▸ hkY) hjZ ▸ hαY
      · exact mono k j Y Z lt hkY hjZ α hαY
      · rcases (succ j).mp gt with hji | eq
        · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) j
            ((hκ.1.mem (hf.input_mem_of_pairMember hjβ)).transitive i hij j hji)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) i ((hZF.1.eq_of_same_members j i eq) ▸ hij)).elim
    exact above α hαZ hα
  obtain_dep ⟨q, cap⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) N κ
  have into i α (hiα : M.PairMember I i α f) : M.mem α q := by
    obtain_dep ⟨j, X, Y, _, _, hjY, hα, hαY, _⟩ := (sat i α).mp (select i α hiα)
    exact (cap α).mpr ⟨(union α).mpr ⟨j, Y, hjY, hαY⟩, hα⟩
  have inj : M.IsSetInjectionFromTo I f κ q := by
    refine ⟨⟨hf.1, hf.2.1, fun i hi => (hf.2.2 i hi).imp fun α hα => ⟨into i α hα.2, hα.2⟩⟩, ?_⟩
    intro i j α hiα hjα
    rcases hκ.1.wellOrder.linear.compare i (hf.input_mem_of_pairMember hiα)
        j (hf.input_mem_of_pairMember hjα) with eq | lt | gt
    · exact hZF.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) α (increasing i j α α lt hiα hjα)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) α (increasing j i α α gt hjα hiα)).elim
  obtain_dep ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I (fun x hx => ((cap x).mp hx).2)
  exact ⟨q, cap, ZF.equinumerous_of_cardinalLessOrEqual hZF I ⟨g, hg⟩ ⟨f, inj⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureHullChainSize

section _merged_1_MeasureHullChainLimit
/-! # 测度扩壳长链极限处的实际保持

有向并的完整初等性来自内部有限参数截取；正则性控制严格少于 κ 个小壳
的并。低片段等式逐点沿同一实际并传递。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 原模型内的非空小有向好壳族，其实际并仍是好壳。 -/
theorem mc_hull_union_l (hZFC : M.Models ZFC) {ω κ c H R V B D N μ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsRegularCardinal I κ) (hωκ : M.mem ω κ)
    (model : Smdl_d I c H R) (hne : ∃ X, M.mem X D) (union : M.IsUnionOf N D)
    (directed : ∀ X Y, M.mem X D → M.mem Y D →
      ∃ Z, M.mem Z D ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z)
    (stages : ∀ X, M.mem X D → Mc_hull_d I ω κ c H R V B X)
    (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual I D μ) : Mc_hull_d I ω κ c H R V B N := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨d, S, sub, elem⟩ := mh_elementary_union_l I hZF hω model hne union directed (by
    intro X hx
    obtain_dep ⟨_, d, S, μ, sub, elem, _⟩ := stages X hx
    exact ⟨d, S, sub, elem⟩)
  obtain_dep ⟨ν, hν, size⟩ := ZFC.small_union_l I hZFC hω hκ hωκ hμ small union (by
    intro X hx
    obtain_dep ⟨_, d, S, μ, _, _, hμ, size, _⟩ := stages X hx
    exact ⟨μ, hμ, size⟩)
  obtain ⟨X₀, hx₀⟩ := hne
  have base := (stages X₀ hx₀).1
  refine_pack ⟨fun x hx => (union x).mpr ⟨X₀, hx₀, base x hx⟩, d, S, ν, sub, elem, hν, size, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hxN, hxV⟩
    obtain_dep ⟨X, hxD, hxX⟩ := (union x).mp hxN
    obtain_dep ⟨_, d, S, μ, _, _, _, _, low⟩ := stages X hxD
    exact (low x).mp ⟨hxX, hxV⟩
  · rintro ⟨hxB, hxV⟩
    exact ⟨(union x).mpr ⟨X₀, hx₀, base x hxB⟩, hxV⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureHullChainLimit

section _merged_2_MeasureHullChainInvariant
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
    obtain_dep ⟨Y, _, hkY⟩ := fn.2.2 k (hκ.isCardinal.1.transitive j hj k hk)
    have state := earlier k hk Y hkY
    have step : Mc_hull_d I ω κ c H R V B X ∧ Mc_growth_d κ Y X :=
      (next k j Y X succ hkY hjX).elim And.right (fun h => (h.1 state.1).elim)
    refine ⟨step.1, fun l Z hl hlZ => ?_⟩
    rcases (succ l).mp hl with hlk | eq
    · exact fun x hx => step.2.1 x (state.2 l Z hlk hlZ x hx)
    · have eq := hZF.1.eq_of_same_members l k eq
      have ez := fn.1.2 k Z Y (eq ▸ hlZ) hkY
      exact ez.symm ▸ step.2.1
  · obtain_dep ⟨f, cut⟩ := ZF.exists_restriction hZF I C j
    have ff := cut.isSetFunctionFromTo fn (hκ.isCardinal.1.transitive j hj)
    obtain_dep ⟨D, range⟩ := ZF.exists_range_of_setFunction hZF I ff.1 ff.2.1
    have source Y (hy : M.mem Y D) : ∃ k, M.mem k j ∧ M.PairMember I k Y C := by
      obtain_dep ⟨k, hkY⟩ := (range Y).mp hy
      exact ⟨k, (cut.2 k Y).mp hkY⟩
    have stages Y (hy : M.mem Y D) : Mc_hull_d I ω κ c H R V B Y := by
      obtain_dep ⟨k, hk, hkY⟩ := source Y hy
      exact (earlier k hk Y hkY).1
    have union : M.IsUnionOf X D := fun x => (limit j X lim hjX x).trans
      ⟨fun ⟨k, Y, hk, hkY, hxY⟩ => ⟨Y, (range Y).mpr ⟨k, (cut.2 k Y).mpr ⟨hk, hkY⟩⟩, hxY⟩,
        fun ⟨Y, hy, hxY⟩ => (source Y hy).elim fun k hk => ⟨k, Y, hk.1, hk.2, hxY⟩⟩
    obtain_dep ⟨k, hk⟩ := lim.2.1
    obtain_dep ⟨Y₀, _, hkY₀⟩ := ff.2.2 k hk
    have hYD := (range Y₀).mpr ⟨k, hkY₀⟩
    have directed Y Z (hy : M.mem Y D) (hz : M.mem Z D) :
        ∃ W, M.mem W D ∧ M.MemberSubset Y W ∧ M.MemberSubset Z W := by
      obtain_dep ⟨k, hk, hkY⟩ := source Y hy
      obtain_dep ⟨l, hl, hlZ⟩ := source Z hz
      rcases jo.wellOrder.linear.compare k hk l hl with eq | kl | lk
      · have eq := hZF.1.eq_of_same_members k l eq
        have eq := fn.1.2 l Y Z (eq ▸ hkY) hlZ
        exact ⟨Z, hz, eq ▸ (fun _ h => h), fun _ h => h⟩
      · exact ⟨Z, hz, (earlier l hl Z hlZ).2 k Y kl hkY, fun _ h => h⟩
      · exact ⟨Y, hy, fun _ h => h, (earlier k hk Y hkY).2 l Z lk hlZ⟩
    have fD : M.IsSetFunctionFromTo I f j D := ⟨ff.1, ff.2.1, fun k hk =>
      (ff.2.2 k hk).imp fun Y hy => ⟨(range Y).mpr ⟨k, hy.2⟩, hy.2⟩⟩
    obtain_dep ⟨id, hid⟩ := ZF.exists_identityBijection hZF I j
    have small := ZF.ordinal_image_bound_l I hZF jo ⟨id, hid.1⟩ fD
      (fun Y hy => ((range Y).mp hy).imp fun k hk => ⟨ff.input_mem_of_pairMember hk, hk⟩)
    refine ⟨mc_hull_union_l I hZFC hω hκ hωκ model ⟨Y₀, hYD⟩ union directed stages hj small, ?_⟩
    exact fun k Y hk hkY x hx => (limit j X lim hjX x).mpr ⟨k, Y, hk, hkY, hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_2_MeasureHullChainInvariant

section _merged_3_MeasureHullContinuous
/-! # 幂集值域上的实际连续序数递归

后继运算是一张已经给出的 P(H)→P(H) 函数图。零步取 B，极限步取此前
值域的并；这个并仍是 H 的子集。全表由 ZF 序数递归生成，不输入好壳谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Mc_follow_d / mc_follow_m (P B F x y) in M using I :=
  ⟪x ∈ P ∧ Formula.satisfies_orderedPairMem_iff(x, y, F) ∨ ¬ x ∈ P ∧
    Formula.satisfies_extensionalEq_iff_eq(y, B)⟫

set_predicate Mc_drive_d / mc_drive_m (P B F g y) in M using I :=
  ⟪Formula.satisfies_isZeroLengthSequence_iff(g) ∧
    Formula.satisfies_extensionalEq_iff_eq(y, B) ∨ (∃ x5, Formula.satisfies_isSuccessorLengthSequenceWithLast_iff(g, x5) ∧
    Mc_follow_d(P, B, F, x5, y)) ∨ Formula.satisfies_isLimitLengthSequenceWithUnion_iff(g, y)⟫

/-- 实际 κ 长连续表；无好壳、初等性或极限闭包附加字段。 -/
theorem mc_continuous_l (hZF : M.Models ZF) {κ H P B F : M.Domain}
    (hκ : M.IsOrdinal κ) (power : M.IsPowerSetOf P H) (hB : M.mem B P)
    (hF : M.IsSetFunctionFromTo I F P P) : ∃ C, M.IsSetFunctionFromTo I C κ P ∧
      (∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → M.PairMember I o B C) ∧
      (∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → M.PairMember I X Y F) ∧
      ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X C →
        ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y C ∧ M.mem x Y := by
  let φ : BinarySchema 3 := {
    code := closedₛ mc_drive_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases B (fun _ => P)), fun _ => B⟩
  have sat g y : φ.denote ρ g y ↔ Mc_drive_d I P B F g y := readₛ mc_drive_sat_l I hZF.1 ..
  have follow x : ∃ y, Mc_follow_d I P B F x y ∧ ∀ z, Mc_follow_d I P B F x z → z = y := by
    by_cases hx : M.mem x P
    · obtain_dep ⟨y, _, edge⟩ := hF.2.2 x hx
      exact ⟨y, .inl ⟨hx, edge⟩, fun z h => h.elim (fun h => hF.1.2 x z y h.2 edge) (fun h => (h.1 hx).elim)⟩
    · exact ⟨B, .inr ⟨hx, rfl⟩, fun z h => h.elim (fun h => (hx h.1).elim) And.right⟩
  have global := ZF.zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences hZF I
    (fun y => y = B) (Mc_follow_d I P B F) ⟨B, rfl, fun _ h => h⟩ follow
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) κ P := by
    rintro g ⟨_, a, _, ordinal, fn⟩
    obtain_dep ⟨y, hy, unique⟩ := global g ⟨a, ordinal, fn.1, fn.2.1⟩
    exact ⟨y, (sat g y).mpr hy, fun z hz => unique z ((sat g z).mp hz)⟩
  have into : M.MapsSequencesInBelowInto I (φ.denote ρ) κ P := by
    rintro g y ⟨_, a, _, _, fn⟩ hy
    rcases (sat g y).mp hy with ⟨_, rfl⟩ | ⟨x, last, next⟩ | ⟨_, _, _, T, range, union⟩
    · exact hB
    · obtain_dep ⟨i, _, _, _, _, edge⟩ := last
      have hx := fn.output_mem_of_pairMember edge
      exact next.elim (fun h => hF.output_mem_of_pairMember h.2) (fun h => (h.1 hx).elim)
    · apply (power y).mpr
      intro x hx
      obtain_dep ⟨A, hAT, hxA⟩ := (union x).mp hx
      obtain_dep ⟨i, edge⟩ := (range A).mp hAT
      exact (power A).mp (fn.output_mem_of_pairMember edge) x hxA
  obtain_dep ⟨C, run⟩ := ZF.recursiveSequenceIn_exists hZF I ρ φ hκ hκ (.inl rfl) functional into
  have fn := run.1.2
  have read j X (edge : M.PairMember I j X C) : ∃ g, M.IsRestrictionOf I g C j ∧
      M.IsSequenceOfLength I g j ∧ Mc_drive_d I P B F g X := by
    have hj := fn.input_mem_of_pairMember edge
    obtain_dep ⟨g, cut, step⟩ := run.2 j hj X edge
    have fg := cut.isSetFunctionFromTo fn (hκ.transitive j hj)
    exact ⟨g, cut, ⟨hκ.mem hj, fg.1, fg.2.1⟩, (sat g X).mp step⟩
  refine ⟨C, fn, ?_, ?_, ?_⟩
  · intro o empty ho
    obtain_dep ⟨X, _, edge⟩ := fn.2.2 o ho
    obtain_dep ⟨g, _, shape, step⟩ := read o X edge
    have zero : M.IsZeroLengthSequence I g := ⟨o, shape, empty⟩
    rcases step with ⟨_, eq⟩ | ⟨Y, succ, _⟩ | lim
    · exact eq ▸ edge
    · exact (zero.not_successorLength hZF.1 succ).elim
    · exact (zero.not_limitLength hZF.1 lim).elim
  · intro i j X Y successor hiX hjY
    obtain_dep ⟨g, cut, shape, step⟩ := read j Y hjY
    have last : M.IsSuccessorLengthSequenceWithLast I g X :=
      ⟨i, hκ.mem (fn.input_mem_of_pairMember hiX), j, successor, shape,
        (cut.2 i X).mpr ⟨successor.predecessor_mem, hiX⟩⟩
    rcases step with ⟨zero, _⟩ | ⟨Z, last', next⟩ | lim
    · exact (zero.not_successorLength hZF.1 last).elim
    · have eq := last'.last_eq hZF.1 last
      subst Z
      exact next.elim And.right (fun h => (h.1 (fn.output_mem_of_pairMember hiX)).elim)
    · exact (last.not_limitLength hZF.1 lim).elim
  · intro j X limit edge
    obtain_dep ⟨g, cut, shape, step⟩ := read j X edge
    obtain_dep ⟨U, hu⟩ := ZF.exists_limitLengthSequenceWithUnion hZF I shape limit
    rcases step with ⟨zero, _⟩ | ⟨Y, succ, _⟩ | ⟨_, _, _, T, range, union⟩
    · exact (zero.not_limitLength hZF.1 hu).elim
    · exact (succ.not_limitLength hZF.1 hu).elim
    · intro x
      refine (union x).trans ⟨?_, ?_⟩
      · rintro ⟨Y, hYT, hx⟩
        obtain_dep ⟨i, edge⟩ := (range Y).mp hYT
        exact ⟨i, Y, ((cut.2 i Y).mp edge).1, ((cut.2 i Y).mp edge).2, hx⟩
      · rintro ⟨i, Y, hi, edge, hx⟩
        exact ⟨Y, (range Y).mpr ⟨i, (cut.2 i Y).mpr ⟨hi, edge⟩⟩, hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_3_MeasureHullContinuous

section _merged_4_MeasureHullChain
/-! # 从原测度构造的真实 κ 长连续初等扩壳链

所有后继由已完成的扩壳定理给出；实际超限递归产生整张表，内部归纳
核验各阶段，最终并的 κ 大序数迹由严格递增图及 Cantor–Bernstein 得到。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Mc_chain_d (ω κ c H R V B P C N : M.Domain) : Prop where
  power : M.IsPowerSetOf P H
  function : M.IsSetFunctionFromTo I C κ P
  first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → M.PairMember I o B C
  stages : ∀ i X, M.PairMember I i X C → Mc_hull_d I ω κ c H R V B X
  increasing : Cc_increasing_d I C
  growth : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → Mc_growth_d κ X Y
  continuous : ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X C →
    ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y C ∧ M.mem x Y
  union : Cc_union_d I C N

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}}

/-- κ 长连续链、最终完整初等壳、低迹等式及 κ 大序数迹同时实际产生。 -/
theorem mc_chain_exists_l (hZFC : M.Models ZFC) {ω χ c H R κ U ρ V B : M.Domain}
    (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
    (hκB : M.mem κ B) (hUB : M.mem U B) (hVB : M.mem V B)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ρ V)
    (base : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B B) :
    ∃ P C N d S, Mc_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B P C N ∧
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R N S ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d ∧ M.MemberSubset B N ∧
      (∀ y, M.mem y N ∧ M.mem y V ↔ M.mem y B ∧ M.mem y V) ∧
      ∃ q, Sp_inter_d κ N q ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) q κ := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU nonprincipal complete, ω, U, hω, hωκ, hU, nonprincipal, complete⟩
  have regular := measurable.regular_l I hZF
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet hZF H
  obtain_dep ⟨F, fnF, selected⟩ := mc_choice_l hZFC hω hχ hωχ hH model hκB hUB hVB hωκ hκ hU
    nonprincipal complete hρ rank base power
  have hBP : M.mem B P := by
    obtain_dep ⟨_, d, S, μ, sub, _, _, _, _⟩ := base
    exact (power B).mpr sub.subset
  obtain_dep ⟨C, fnC, first, next, limit⟩ := mc_continuous_l I hZF hκ power hBP fnF
  have step i j X Y (succ : M.SuccessorOf j i) (hiX : M.PairMember I i X C) (hjY : M.PairMember I j Y C) :=
    selected X Y (next i j X Y succ hiX hjY)
  have invariant := mc_chain_invariant_l I hZFC hω regular hωκ model.1 base fnC first step limit
  have stages i X (hiX : M.PairMember I i X C) : Mc_hull_d I ω κ c H R V B X :=
    (invariant i (fnC.input_mem_of_pairMember hiX) X hiX).1
  have mono : Cc_increasing_d I C := fun i j X Y hij hiX hjY =>
    (invariant j (fnC.input_mem_of_pairMember hjY) Y hjY).2 i X hij hiX
  have growth i j X Y (succ : M.SuccessorOf j i) (hiX : M.PairMember I i X C) (hjY : M.PairMember I j Y C) :
      Mc_growth_d κ X Y := (step i j X Y succ hiX hjY).elim (fun h => h.2.2)
        (fun h => (h.1 (stages i X hiX)).elim)
  obtain_dep ⟨D, range⟩ := ZF.exists_range_of_setFunction hZF I fnC.1 fnC.2.1
  obtain_dep ⟨N, union⟩ := KP.exists_union (ZF.modelsKP hZF) D
  have allUnion : Cc_union_d I C N := fun x => (union x).trans
    ⟨fun ⟨X, hx, hxX⟩ => ((range X).mp hx).elim fun i hiX => ⟨i, X, hiX, hxX⟩,
      fun ⟨i, X, hiX, hxX⟩ => ⟨X, (range X).mpr ⟨i, hiX⟩, hxX⟩⟩
  obtain_dep ⟨X₀, _, hωX₀⟩ := fnC.2.2 ω hωκ
  have hX₀ := (range X₀).mpr ⟨ω, hωX₀⟩
  have directed X Y (hx : M.mem X D) (hy : M.mem Y D) :
      ∃ Z, M.mem Z D ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z := by
    obtain_dep ⟨i, hiX⟩ := (range X).mp hx
    obtain_dep ⟨j, hjY⟩ := (range Y).mp hy
    rcases hκ.wellOrder.linear.compare i (fnC.input_mem_of_pairMember hiX)
        j (fnC.input_mem_of_pairMember hjY) with eq | lt | gt
    · have eq := hZF.1.eq_of_same_members i j eq
      have eq := fnC.1.2 j X Y (eq ▸ hiX) hjY
      exact ⟨Y, hy, eq ▸ (fun _ h => h), fun _ h => h⟩
    · exact ⟨Y, hy, mono i j X Y lt hiX hjY, fun _ h => h⟩
    · exact ⟨X, hx, fun _ h => h, mono j i Y X gt hjY hiX⟩
  obtain_dep ⟨d, S, sub, elem⟩ := mh_elementary_union_l I hZF hω model.1 ⟨X₀, hX₀⟩ union directed (by
    intro X hx
    obtain_dep ⟨i, hiX⟩ := (range X).mp hx
    obtain_dep ⟨_, d, S, μ, sub, elem, _⟩ := stages i X hiX
    exact ⟨d, S, sub, elem⟩)
  have incl : M.MemberSubset B N := fun y hy => (allUnion y).mpr ⟨ω, X₀, hωX₀, (stages ω X₀ hωX₀).1 y hy⟩
  have low y : M.mem y N ∧ M.mem y V ↔ M.mem y B ∧ M.mem y V := by
    refine ⟨?_, fun hy => ⟨incl y hy.1, hy.2⟩⟩
    rintro ⟨hyN, hyV⟩
    obtain_dep ⟨i, X, hiX, hyX⟩ := (allUnion y).mp hyN
    obtain_dep ⟨_, d, S, μ, _, _, _, _, same⟩ := stages i X hiX
    exact (same y).mp ⟨hyX, hyV⟩
  obtain_dep ⟨q, cap, size⟩ := mc_trace_size_l I hZFC regular.isLimitOrdinal fnC mono growth allUnion
  exact_pack ⟨P, C, N, d, S, ⟨power, fnC, first, stages, mono, growth, limit, allUnion⟩,
    sub, elem, incl, low, q, cap, size⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_4_MeasureHullChain
