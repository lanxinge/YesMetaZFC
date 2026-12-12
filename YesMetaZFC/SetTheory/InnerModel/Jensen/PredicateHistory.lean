import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMacro

/-! # 带谓词 Jensen 宏层的有界历史

历史中每一行由宏后继的有界判定或前值的并校验。末行和前缀使用同一条
检查公式，因而能从层内记录恢复背景模型中的层级值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (h : M.Models KP)

private set_predicate Ra_row_d / ra_row_m (A i B F U) in M using h, h.1 :=
  ⟪(∃ j ∈ i, KP.succ0_sat_l(i, j) ∧ ∃ V ∈ B, rd_entry0_sat_l(j, V, F) ∧ Ra_macro_d(A, V, U)) ∨
    (∀ j ∈ i, ¬ KP.succ0_sat_l(i, j)) ∧
    (∀ t ∈ U, ∃ j ∈ i, ∃ V ∈ B, rd_entry0_sat_l(j, V, F) ∧ t ∈ V) ∧
    ∀ j ∈ i, ∀ V ∈ B, rd_entry0_sat_l(j, V, F) → V ⊆ U⟫

set_predicate Ra_history_d / ra_history_m (A a Y F) in M using h, h.1 :=
  ⟪KP.ord0_sat_l(a) ∧ Fn0_d(a, Y, F) ∧
    (∀ i ∈ a, ∀ U ∈ Y, rd_entry0_sat_l(i, U, F) → Ra_row_d(A, i, Y, F, U)) ∧
    Ra_row_d(A, a, Y, F, Y)⟫

end

private theorem ra_row_delta_l {n} (A i B F U : Term n) : (ra_row_m A i B F U).IsDelta0 := by
  refine .disj (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (ra_macro_delta_l ..))))) ?_
  exact .conj (.forallMem _ (.neg (KP.succ0_delta_l ..)))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom _ _ _)))))

theorem ra_history_delta_l {n} (A a Y F : Term n) : (ra_history_m A a Y F).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (ra_row_delta_l ..))))
      (ra_row_delta_l ..)))

private theorem ra_row_intro_l (Z : M.Models ZF) {A i B F U : M.Domain} (oi : M.IsOrdinal i)
    (find : ∀ j, M.mem j i → ∃ V, M.mem V B ∧ Rd_entry_d j V F)
    (prev : ∀ j, M.mem j i → ∀ V, Rd_entry_d j V F → Ja_value_d A j V)
    (hu : Ja_value_d A i U) : Ra_row_d A i B F U := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  rcases oi.classify h.1 with he | ⟨j, oj, hs⟩ | hl
  · exact Or.inr ⟨fun j hj => (he j hj).elim,
      fun t ht => (ja_zero_l K he hu t ht).elim, fun j hj => (he j hj).elim⟩
  · obtain_dep ⟨V, hVB, hv⟩ := find j hs.predecessor_mem
    have hV := prev j hs.predecessor_mem V hv
    exact Or.inl ⟨j, hs.predecessor_mem, hs, V, hVB, hv,
      (ra_macro_iff_l Z).mpr ⟨ja_value_trans_l K hV, ja_successor_l K oj hs hV hu⟩⟩
  · refine Or.inr ⟨fun j hj hs => ?_, fun t ht => ?_, fun j hj V _ hv t ht => ?_⟩
    · obtain_dep ⟨k, hk, hjk⟩ := hl.2.2 j hj
      rcases (hs k).mp hk with hkj | eq
      · exact KP.mem_irrefl_d h k ((oi.mem hk).transitive j hjk k hkj)
      · exact KP.mem_irrefl_d h j (h.1.eq_of_same_members k j eq ▸ hjk)
    · obtain_dep ⟨j, hj, V, hv, htV⟩ := (ja_limit_l K hl hu t).mp ht
      obtain_dep ⟨W, hWB, hw⟩ := find j hj
      have eq := ja_value_unique_l K hv (prev j hj W hw)
      exact ⟨j, hj, W, hWB, hw, eq ▸ htV⟩
    · exact (ja_limit_l K hl hu t).mpr ⟨j, hj, V, prev j hj V hv, ht⟩

private theorem ra_row_unique_l (Z : M.Models ZF) {A i B F U V : M.Domain} (oi : M.IsOrdinal i)
    (uniq : ∀ j x y, Rd_entry_d j x F → Rd_entry_d j y F → x = y)
    (hu : Ra_row_d A i B F U) (hv : Ra_row_d A i B F V) : U = V := by
  let h := ZF.modelsKP Z
  rcases hu with ⟨j, hj, hs, X, _, ex, hu⟩ | ⟨hn, hU, iu⟩
  · rcases hv with ⟨k, _, ht, Y, _, ey, hv⟩ | ⟨hn, _, _⟩
    · have eq := Structure.SuccessorOf.predecessor_eq h.1 (oi.mem hj) hs ht; subst k
      have eq := uniq j X Y ex ey; subst Y
      exact ja_step_unique_l (ZF.models_kpi_l Z) ((ra_macro_iff_l Z).mp hu).2 ((ra_macro_iff_l Z).mp hv).2
    · exact (hn j hj hs).elim
  · rcases hv with ⟨j, hj, hs, _⟩ | ⟨_, hV, iv⟩
    · exact (hn j hj hs).elim
    · exact h.1.eq_of_same_members U V (fun t => ⟨fun ht => by
        obtain_dep ⟨j, hj, W, hW, he, ht⟩ := hU t ht
        exact iv j hj W hW he t ht,
        fun ht => by
          obtain_dep ⟨j, hj, W, hW, he, ht⟩ := hV t ht
          exact iu j hj W hW he t ht⟩)

theorem ra_history_intro_l (Z : M.Models ZF) {A a Y F : M.Domain} (oa : M.IsOrdinal a)
    (hf : Fn0_d a Y F) (prev : ∀ i U, Rd_entry_d i U F → Ja_value_d A i U)
    (hy : Ja_value_d A a Y) : Ra_history_d A a Y F := by
  have row {i U : M.Domain} (oi : M.IsOrdinal i) (sub : M.MemberSubset i a) (hu : Ja_value_d A i U) :=
    ra_row_intro_l Z oi (fun j hj => hf.2.1 j (sub j hj)) (fun j _ V hv => prev j V hv) hu
  exact ⟨oa, hf, fun i hi U _ hv => row (oa.mem hi) (oa.transitive i hi) (prev i U hv), row oa (fun _ ht => ht) hy⟩

/-- 有界历史没有额外解，逐行恢复唯一的背景层值。 -/
theorem ra_history_sound_l (Z : M.Models ZF) {A a Y F : M.Domain} (hf : Ra_history_d A a Y F) :
    Ja_value_d A a Y ∧ ∀ i U, Rd_entry_d i U F → Ja_value_d A i U := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let fn := fn0_function_l h hf.2.1
  have sound i (oi : M.IsOrdinal i) (sub : M.MemberSubset i a)
      (prev : ∀ j, M.mem j i → ∀ V, Rd_entry_d j V F → Ja_value_d A j V)
      U (hu : Ra_row_d A i Y F U) : Ja_value_d A i U := by
    obtain ⟨V, hv⟩ := ja_value_exists_l K A i
    have r := ra_row_intro_l Z oi (fun j hj => hf.2.1.2.1 j (sub j hj)) prev hv
    exact ra_row_unique_l Z oi fn.1.2 r hu ▸ hv
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => A), fun _ => Y⟩
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (ja_value_m (.bound 3) (.bound 1) .newest)) }
  have sat i : φ.denote ρ i ↔ ∀ U, Rd_entry_d i U F → Ja_value_d A i U := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l h.1, ja_value_sat_l]; rfl
  have history := (KPi.models_iff_l.mp K).2 φ ρ (by
    intro i ih
    apply (sat i).mpr
    intro U hu
    obtain ⟨hi, hUY⟩ := hf.2.1.bound_l hu
    exact sound i (hf.1.mem hi) (hf.1.transitive i hi) (fun j hj => (sat j).mp (ih j hj))
      U (hf.2.2.1 i hi U hUY hu))
  have prev i := (sat i).mp (history i)
  exact ⟨sound a hf.1 (fun _ h => h) (fun j _ => prev j) Y hf.2.2.2, prev⟩

theorem ra_history_congr_l (Z : M.Models ZF) {A B a Y F : M.Domain} (hf : Ra_history_d A a Y F)
    (same : ∀ t, M.mem t Y → (M.mem t A ↔ M.mem t B)) : Ra_history_d B a Y F := by
  let K := ZF.models_kpi_l Z
  obtain ⟨hy, hist⟩ := ra_history_sound_l Z hf
  refine ra_history_intro_l Z hf.1 hf.2.1 (fun i U hi => ?_) (ja_value_congr_l K hf.1 hy same)
  have hi' := hf.2.1.bound_l hi
  exact ja_value_congr_l K (hf.1.mem hi'.1) (hist i U hi)
    (fun t ht => same t (ja_value_trans_l K hy U hi'.2 t ht))

end YesMetaZFC.SetTheory.InnerModel
