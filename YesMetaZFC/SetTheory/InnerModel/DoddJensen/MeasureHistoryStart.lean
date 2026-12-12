import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryUnion

/-! # 单测度迭代的起始历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 单点历史保存源层、测度和恒等箭头。 -/
theorem dj_history_root_l (Z : M.Models ZF) {z D X U : M.Domain}
    (zero : ∀ x, ¬ M.mem x z) (stage : Dj_stage_d D X U) :
    let k := ZF.modelsKP Z
    ∃ β L Q G K V, M.SuccessorOf β z ∧ Dj_history_d k D X U β L Q G K V ∧
      Dj_lim_diagram_d (kp_pair_l k) β L Q G K := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨β, L, Q, G, K, c, A, R, e, hβ, chart, model, zc, zd, _, _⟩ :=
    dj_diagram_root_l Z zero stage
  have emptyFn : M.IsSetFunction I z :=
    ⟨fun p hp => (zero p hp).elim, fun _ _ _ ⟨p, _, hp⟩ _ => (zero p hp).elim⟩
  have emptyDom : M.IsDomainOf I z z :=
    fun i => ⟨fun hi => (zero i hi).elim, fun ⟨_, p, _, hp⟩ => (zero p hp).elim⟩
  obtain_dep ⟨V, vf, vs⟩ := Structure.IsSequenceOfLength.exists_append (value := U) k I
    ⟨Structure.IsOrdinal.of_no_members zero, emptyFn, emptyDom⟩ chart.relation.order.ordinal hβ
  have zu := (vs z U).mpr (.inr ⟨rfl, rfl⟩)
  have stage_eq {i a Y W d S} (s : Dj_at_d Q K V i a Y W d S) :
      i = z ∧ a = D ∧ Y = X ∧ W = U ∧ d = c ∧ S = R := by
    have hi := (chart.index_domain i).mpr ⟨a, s.1⟩
    have iz := ((hβ i).mp hi).elim (fun hz => (zero i hz).elim) (Z.1.eq_of_same_members i z)
    subst i
    have ea := chart.index_function.2 z a D s.1 zd
    have ew := vf.2.1.2 z W U s.2.1 zu
    have ed := chart.relation.model_function.2 z d c s.2.2.1 zc
    subst d
    obtain ⟨ey, er⟩ := smdl_unique_l I ((smdl0_iff_l k).mp s.2.2.2) model.2.1
    exact ⟨rfl, ea, ey, ew, rfl, er⟩
  refine ⟨β, L, Q, G, K, V, hβ, ⟨chart.relation, fun i hi j hj => chart.linear i j hi hj,
    chart.index_function, chart.index_domain, vf.2.1, vf.2.2, ?_, chart.critical, ?_, ?_, ?_⟩, chart⟩
  · intro i a Y W d S s
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := stage_eq s
    exact ⟨stage, A, model⟩
  · intro i a Y W d S _ s
    obtain ⟨_, ea, ey, ew, _, _⟩ := stage_eq s
    exact ⟨ea, ey, ew⟩
  · intro i j a Y W d S b Y' W' d' S' ij _ sj
    obtain ⟨rfl, _, _, _, _, _⟩ := stage_eq sj
    exact (zero i ij.predecessor_mem).elim
  · intro j b Y W d S oj sj
    obtain ⟨rfl, _, _, _, _, _⟩ := stage_eq sj
    obtain_dep ⟨x, hx⟩ := oj.2.1
    exact (zero x hx).elim

end YesMetaZFC.SetTheory.InnerModel
