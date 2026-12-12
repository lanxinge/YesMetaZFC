import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # 单测度层内临界点的正则性

若短序列无界，在原 Jensen 层内为每个序数选出一个越过它的索引。
尾集上的这张函数图回归，正规性把它压成常值，与相应值的尾集矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theorem Dj_stage_d.limit_l {D X U : M.Domain} (h : Dj_stage_d D X U) : M.IsLimitOrdinal D := by
  refine ⟨h.ordinal, h.ultra.proper D h.ultra.base.top, ?_⟩
  intro x hx
  obtain_dep ⟨A, ha, tail⟩ := h.tails x hx
  obtain_dep ⟨i, hi⟩ := h.ultra.proper A ha
  exact ⟨i, h.ultra.base.bounds A ha i hi, tail i hi⟩

private set_predicate Dj_overtake_d / dj_overtake_m (D f a i) in M :=
  ⟪∃ y ∈ D, rd_entry0_sat_l(a, y, f) ∧ i ∈ y⟫

/-- 源层已有的短序列以临界点以下的序数为界。 -/
theorem Dj_stage_d.bounded_l (Z : M.Models ZF) {D X U α f : M.Domain}
    (h : Dj_stage_d D X U) (lt : M.mem α D) (hf : M.mem f X) (fn : Fn0_d α D f) :
    ∃ b, M.mem b D ∧ ∀ i y, Rd_entry_d i y f → M.mem y b := by
  classical
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, oa, hX⟩ := h.level
  have tr := ja_value_trans_l K hX
  have αX := tr D h.index α lt
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ dj_overtake_m (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)) }
  let ρ : Env M 2 := ⟨fun i => [f, D].get i, fun _ => f⟩
  have sat a i : φ.toBinarySchema.denote ρ a i ↔ Dj_overtake_d D f a i := by
    simp only [φ, schema_read, dj_overtake_sat_l Z.1]; rfl
  apply Classical.byContradiction
  intro no
  have total i (hi : M.mem i D) : ∃ a, M.mem a α ∧ φ.toBinarySchema.denote ρ a i := by
    apply Classical.byContradiction
    intro fail
    obtain_dep ⟨b, hb, ib⟩ := h.limit_l.2.2 i hi
    refine no ⟨b, hb, ?_⟩
    intro a y ay
    obtain_dep ⟨ha, hy⟩ := fn.bound_l ay
    rcases h.ordinal.compare_eq_l Z.1 hy hi with rfl | yi | iy
    · exact ib
    · exact (h.ordinal.mem hb).transitive i ib y yi
    · exact (fail ⟨a, ha, (sat a i).mpr ⟨y, hy, ay, iy⟩⟩).elim
  obtain_dep ⟨g, hg, fg, read⟩ := ja_uniform_l Z oa hX h.index αX φ ρ
    (Fin.cases hf (Fin.cases h.index (fun i => i.elim0))) total
  obtain_dep ⟨A, ha, tail⟩ := h.tails α lt
  obtain_dep ⟨i, V, _, hv, val⟩ := h.normal A g ha hg (fg.mono_target_l (tr α αX)) (fun b j hb bj =>
    (h.ordinal.mem (h.ultra.base.bounds A ha b hb)).transitive α (tail b hb) j (fg.bound_l bj).2)
  obtain_dep ⟨t, ht⟩ := h.ultra.proper V hv
  obtain_dep ⟨y, hy, iy⟩ := fn.2.1 i (fg.bound_l (val t ht)).2
  obtain_dep ⟨B, hb, tail'⟩ := h.tails y hy
  obtain_dep ⟨C, hc, cv, cb⟩ := h.ultra.base.meet V B hv hb
  obtain_dep ⟨j, hj⟩ := h.ultra.proper C hc
  obtain_dep ⟨x, hx, ix, jx⟩ := (sat i j).mp (read j i (val j (cv j hj)))
  have eq := fn.2.2 i (fn.bound_l ix).1 x hx y hy ix iy
  exact KP.mem_irrefl_d (ZF.modelsKP Z) y
    ((h.ordinal.mem hy).transitive j (eq ▸ jx) y (tail' j (cb j hj)))

variable (e : Extensional M) in
private set_predicate Dj_inverse_d / dj_inverse_m (D f z a i) in M using e :=
  ⟪rd_entry0_sat_l(a, i, f) ∨ (Formula.satisfies_extensionalEq_iff_eq(a, z) ∧
    ∀ b ∈ D, ¬ rd_entry0_sat_l(b, i, f))⟫

/-- 临界点不能在原层中单射进较小序数，逆函数在同一层内构造。 -/
theorem Dj_stage_d.no_injection_l (Z : M.Models ZF) {D X U α f : M.Domain}
    (h : Dj_stage_d D X U) (lt : M.mem α D) (hf : M.mem f X) :
    ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D α := by
  classical
  intro inj
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  obtain_dep ⟨a, oa, hX⟩ := h.level
  obtain_dep ⟨z, hz⟩ := h.limit_l.2.1
  have tr := ja_value_trans_l K hX
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_inverse_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..)
      (.conj (.atom ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))) }
  let ρ : Env M 3 := ⟨fun i => [z, f, D].get i, fun _ => f⟩
  have sat x i : φ.toBinarySchema.denote ρ x i ↔ Dj_inverse_d D f z x i := by
    simp only [φ, schema_read, dj_inverse_sat_l Z.1]; rfl
  have total i (_ : M.mem i α) : ∃ x, M.mem x D ∧ φ.toBinarySchema.denote ρ x i := by
    by_cases hit : ∃ x, M.mem x D ∧ Rd_entry_d x i f
    · obtain_dep ⟨x, hx, hxi⟩ := hit
      exact ⟨x, hx, (sat x i).mpr (.inl hxi)⟩
    · exact ⟨z, hz, (sat z i).mpr (.inr ⟨rfl, fun x hx hxi => hit ⟨x, hx, hxi⟩⟩)⟩
  obtain_dep ⟨g, hg, fg, read⟩ := ja_uniform_l Z oa hX (tr D h.index α lt) h.index φ ρ
    (Fin.cases (tr D h.index z hz) (Fin.cases hf (Fin.cases h.index (fun i => i.elim0)))) total
  obtain_dep ⟨b, hb, bound⟩ := h.bounded_l Z lt hg fg
  obtain_dep ⟨i, hi, bi⟩ := inj.1.2.2 b hb
  obtain_dep ⟨y, _, iy⟩ := fg.2.1 i hi
  rcases (sat y i).mp (read i y iy) with yif | ⟨_, no⟩
  · exact KP.mem_irrefl_d k b (inj.2 y b i yif bi ▸ bound i y iy)
  · exact no b hb bi

/-- 若可接受的宏层已越过临界点，较小序数的内部幂集均在该层中。 -/
theorem Dj_stage_d.power_l (Z : M.Models ZF) {D X U a κ : M.Domain}
    (h : Dj_stage_d D X U) (oa : M.IsOrdinal a) (hx : Ja_value_d U a X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) U a) (da : M.mem D a) (lt : M.mem κ D) :
    ∃ P, M.mem P X ∧ ∀ B, M.mem B P ↔ M.mem B X ∧ M.MemberSubset B κ :=
  ra_acceptable_power_l Z oa hx acc da lt (fun _ hf => h.no_injection_l Z lt hf)

end YesMetaZFC.SetTheory.InnerModel
