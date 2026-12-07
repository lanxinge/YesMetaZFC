import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 序数交迹的实际序型

序型由真实成员同构定义；存在性来自地面良序坍塌，唯一性来自同一规范坍塌。
序数子集的序型不超过原序数；等势于基数 κ 的 κ 子集具有序型 κ。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate fo_iso_native_d / fo_iso_m (X A F) in M satisfies fo_iso_native_sat_l :=
  ⟪fn0_sat_l(X, A, F) ∧ (∀ x3 ∈ A,  ∃ x4, rd_entry0_sat_l(x4, x3, F)) ∧ (∀ x5 x6 x7 x8, rd_entry0_sat_l(x5, x7, F) →
    rd_entry0_sat_l(x6, x8, F) → (x5 ∈ x6 ↔ x7 ∈ x8)) ∧ ∀ x9 x10 x11, rd_entry0_sat_l(x9, x11, F) → rd_entry0_sat_l(x10, x11, F) →
    Formula.satisfies_extensionalEq_iff_eq(x9, x10)⟫

theorem fo_iso_sat_l (hE : Extensional M) {d} (ρ : Env M d) (X A F : Term d) :
    Formula.satisfies ρ (fo_iso_m X A F) ↔ Mc_iso_d (X.eval ρ) (A.eval ρ) (F.eval ρ) := by
  simp only [fo_iso_m, Formula.satisfies_conj_iff, fn0_sat_l hE,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l hE,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩,
    fun h => ⟨h.function, h.onto, h.member, h.injective⟩⟩

set_predicate_rule fo_ordinal := Formula.satisfies_isOrdinal_iff
set_predicate_rule fo_iso := fo_iso_sat_l

set_predicate Fo_type_d / fo_type_m (X α) in M :=
  ⟪fo_ordinal(α) ∧ ∃ f, fo_iso(X, α, f)⟫

theorem Fo_type_d.unique_l (hZF : M.Models ZF) {X α β : M.Domain}
    (h : Fo_type_d (M := M) X α) (k : Fo_type_d X β) : α = β := by
  obtain_dep ⟨ha, f, hf⟩ := h
  obtain_dep ⟨hb, g, hg⟩ := k
  exact (mc_map_unique_l (ZF.models_kpi_l hZF) hf.toMc_map_d hg.toMc_map_d ha.transitive hb.transitive).1

/-- 任意实际序数子集都有真实成员同构到其序型。 -/
theorem fo_type_exists_l (hZF : M.Models ZF) {β X : M.Domain} (hβ : M.IsOrdinal β)
    (sub : M.MemberSubset X β) : ∃ α, Fo_type_d X α := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨R, α, relation, order, type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal hZF I hβ sub
  have ordinal := type.isOrdinal hZF I order
  obtain_dep ⟨f, collapse, range⟩ := type
  have fn : M.IsSetFunctionFromTo I f X α := ⟨collapse.1, collapse.2.1,
    fun x hx => ((collapse.2.1 x).mp hx).imp fun y hxy => ⟨(range y).mpr ⟨x, hxy⟩, hxy⟩⟩
  refine ⟨α, ordinal, f, ⟨fn0_of_function_l (ZF.modelsKP hZF) fn,
    fun y hy => (range y).mp hy, ?_⟩, collapse.isSetInjective hZF I order⟩
  intro a b x y ha hb
  exact ⟨fun ab => (collapse.relation_iff_mem hZF I order ha hb).mp
    ((relation a b).mpr ⟨fn.input_mem_of_pairMember ha, fn.input_mem_of_pairMember hb, ab⟩),
    fun xy => ((relation a b).mp ((collapse.relation_iff_mem hZF I order ha hb).mpr xy)).2.2⟩

/-- 序数内的成员同构不能给出过长序型。 -/
theorem Fo_type_d.bound_l (hZF : M.Models ZF) {β X α : M.Domain}
    (hβ : M.IsOrdinal β) (sub : M.MemberSubset X β) (type : Fo_type_d X α) : α = β ∨ M.mem α β := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨ha, f, iso⟩ := type
  obtain_dep ⟨g, bij, inverse⟩ := ZF.exists_inverseBijectionWithPairs hZF I (iso.bijection_l (ZF.modelsKP hZF))
  have inc i j x y (hij : M.mem i j) (hix : M.PairMember I i x g) (hjy : M.PairMember I j y g) :
      M.mem x y := (iso.member x y i j ((inverse i x).mp hix) ((inverse j y).mp hjy)).mpr hij
  rcases Structure.IsOrdinal.trichotomy hZF.1 ha hβ
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) α β) with eq | lt | gt
  · exact .inl (hZF.1.eq_of_same_members α β eq)
  · exact .inr lt
  · obtain_dep ⟨x, hx, hβx⟩ := bij.1.1.2.2 β gt
    exact (nm_no_drop_l I hZF ha bij.1.1 inc β x hβx (sub x hx)).elim

/-- κ 子集具有 κ 大小时，其真正成员序型恰为 κ。 -/
theorem Fo_type_d.cardinal_l (hZF : M.Models ZF) {κ X α : M.Domain}
    (hκ : M.IsCardinal (kp_pair_l (ZF.modelsKP hZF)) κ)
    (sub : M.MemberSubset X κ) (size : M.Equinumerous (kp_pair_l (ZF.modelsKP hZF)) X κ)
    (type : Fo_type_d X α) : α = κ := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  rcases type.bound_l hZF hκ.1 sub with eq | lt
  · exact eq
  · obtain_dep ⟨_, f, iso⟩ := type
    have eqsize : M.Equinumerous I X α := ⟨f, iso.bijection_l (ZF.modelsKP hZF)⟩
    exact (hκ.2 α lt ((eqsize.symm hZF I).trans hZF I size)).elim

/-- 成员同构在一个点的全部前驱上实际限制，得到该点自身的坍塌图。 -/
theorem fo_iso_predecessors_l (hZF : M.Models ZF) {X B F a y Y : M.Domain}
    (iso : Mc_iso_d X B F) (trans : M.TransitiveSet B) (edge : Rd_entry_d a y F)
    (cut : ∀ x, M.mem x Y ↔ M.mem x X ∧ M.mem x a) : ∃ f, Mc_iso_d Y y f := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨f, rest⟩ := ZF.exists_restriction hZF I F Y
  have sub : M.MemberSubset Y X := fun x hx => ((cut x).mp hx).1
  have base := (iso.bijection_l (ZF.modelsKP hZF)).1.1
  have fn := rest.isSetFunctionFromTo base sub
  have bound x z (h : M.PairMember I x z f) : M.mem z y := by
    obtain_dep ⟨hx, hxz⟩ := (rest.2 x z).mp h
    exact (iso.member x a z y hxz edge).mp ((cut x).mp hx).2
  have ff : M.IsSetFunctionFromTo I f Y y := ⟨fn.1, fn.2.1,
    fun x hx => (fn.2.2 x hx).imp fun z hz => ⟨bound x z hz.2, hz.2⟩⟩
  refine ⟨f, ⟨fn0_of_function_l (ZF.modelsKP hZF) ff, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain_dep ⟨x, hxz⟩ := iso.onto z (trans y (iso.function.bound_l edge).2 z hz)
    have hx := (cut x).mpr ⟨(iso.function.bound_l hxz).1, (iso.member x a z y hxz edge).mpr hz⟩
    exact ⟨x, (rest.2 x z).mpr ⟨hx, hxz⟩⟩
  · intro p q v w hp hq
    exact iso.member p q v w ((rest.2 p v).mp hp).2 ((rest.2 q w).mp hq).2
  · intro p q z hp hq
    exact iso.injective p q z ((rest.2 p z).mp hp).2 ((rest.2 q z).mp hq).2

set_predicate Fo_trace_d / fo_trace_m (β z α) in M :=
  ⟪∃ X, Sp_inter_d(β, z, X) ∧ Fo_type_d(X, α)⟫

theorem Fo_trace_d.unique_l (hZF : M.Models ZF) {β z α γ : M.Domain}
    (h : Fo_trace_d (M := M) β z α) (k : Fo_trace_d β z γ) : α = γ := by
  obtain_dep ⟨X, hx, ha⟩ := h
  obtain_dep ⟨Y, hy, hb⟩ := k
  cases hx.unique_l hZF.1 hy
  exact ha.unique_l hZF hb

/-- 已在 β 内的点无需再次取交迹，序型规格与原点的规格一致。 -/
theorem fo_trace_self_l (hE : Extensional M) {β z α : M.Domain} (sub : M.MemberSubset z β) :
    Fo_trace_d β z α ↔ Fo_type_d z α := by
  have cap : Sp_inter_d β z z := fun x => ⟨fun hx => ⟨hx, sub x hx⟩, And.left⟩
  exact ⟨fun ⟨X, hx, type⟩ => hx.unique_l hE cap ▸ type, fun type => ⟨z, cap, type⟩⟩

/-- 地面上实际收集 z↦ot(z∩β)，其值域有严格的实际集合界 β+1。 -/
theorem fo_trace_function_l (hZF : M.Models ZF) {β : M.Domain} (hβ : M.IsOrdinal β) (A : M.Domain) :
    ∃ B f, M.SuccessorOf B β ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) f A B ∧
      ∀ z α, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z α f ↔ M.mem z A ∧ Fo_trace_d β z α := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨B, hb⟩ := KP.exists_successor (ZF.modelsKP hZF) β
  let φ : BinarySchema 1 := { code := closedₛ fo_trace_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => β, fun _ => β⟩
  have read z α : φ.denote ρ z α ↔ Fo_trace_d β z α := readₛ fo_trace_sat_l hZF.1 ..
  obtain_dep ⟨f, hf, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := A) (target := B) (fun z _ => by
      obtain_dep ⟨X, cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) β z
      obtain ⟨α, type⟩ := fo_type_exists_l hZF hβ (fun x hx => ((cap x).mp hx).2)
      exact ⟨α, (read z α).mpr ⟨X, cap, type⟩⟩)
    (fun z _ α γ ha hg => ((read z α).mp ha).unique_l hZF ((read z γ).mp hg))
    (fun z α _ ha => by
      obtain_dep ⟨X, cap, type⟩ := (read z α).mp ha
      rcases type.bound_l hZF hβ (fun x hx => ((cap x).mp hx).2) with eq | lt
      · exact (hb α).mpr (.inr (eq ▸ fun _ => Iff.rfl))
      · exact (hb α).mpr (.inl lt))
  exact ⟨B, f, hb, hf, fun z α => (graph z α).trans (and_congr_right fun _ => read z α)⟩

end YesMetaZFC.SetTheory.Stationary
