import YesMetaZFC.SetTheory.InnerModel.Computation.Laws
import YesMetaZFC.SetTheory.InnerModel.Computation.Search
import YesMetaZFC.SetTheory.InnerModel.Jensen.Constructibility

section _merged_0_Filter
/-! # 由实际判定程序筛选集合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def cp_filter_l {n} (p : Cp_code n) (q : Cp_code (n + 1)) : Cp_code n :=
  .bunion p (.bunion q (cp_pair_l (.var 1) (.var 1)))

theorem cp_filter_iff_l (hKP : M.Models KP) {n} {p : Cp_code n} {q : Cp_code (n + 1)} {ρ : Env M n}
    {X : M.Domain} {P : M.Domain → Prop} (hp : Cp_eval_d p ρ X)
    (hq : ∀ z, M.mem z X → Cp_decides_d q (ρ.push z) (P z)) (y : M.Domain) :
    Cp_eval_d (cp_filter_l p q) ρ y ↔ ∀ t, M.mem t y ↔ M.mem t X ∧ P t := by
  have emit z (hz : M.mem z X) t :
      (∃ v, Cp_eval_d (.bunion q (cp_pair_l (.var 1) (.var 1))) (ρ.push z) v ∧ M.mem t v) ↔ P z ∧ t = z := by
    obtain_dep ⟨B, hB⟩ := cp_eval_total_l hKP q (ρ.push z)
    rw [cp_bunion_member_l hKP _ hB]
    have hs a v := cp_pair_iff_l hKP
      (show Cp_eval_d (.var 1) ((ρ.push z).push a) z from rfl)
      (show Cp_eval_d (.var 1) ((ρ.push z).push a) z from rfl) v
    constructor
    · rintro ⟨a, ha, v, hv, ht⟩
      exact ⟨((hq z hz B hB a).mp ha).2, (((hs a v).mp hv t).mp ht).elim id id⟩
    · rintro ⟨hzP, ht⟩
      obtain_dep ⟨e, he⟩ := KP.exists_empty hKP
      obtain_dep ⟨v, hv⟩ := KP.exists_pair hKP z z
      exact ⟨e, (hq z hz B hB e).mpr ⟨he, hzP⟩, v, (hs e v).mpr hv, (hv t).mpr (Or.inl ht)⟩
  rw [cp_filter_l, cp_bunion_iff_l hKP _ hp]
  apply forall_congr'; intro t
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨z, hz, h⟩
    obtain_dep ⟨hp, he⟩ := (emit z hz t).mp h
    exact he.symm ▸ ⟨hz, hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨t, ht, (emit t ht t).mpr ⟨hp, rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Filter

section _merged_1_SearchTotal
/-! # 从实际命中阶段到最早停机阶段

归纳发生在模型的原公式成员归纳模式内；即使序数在外部非良基，证明仍成立。
这里仅要求某一步确实命中，构造性公理将在 Δ₁ 编译中负责提供这样的阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem cs_scan_exists_l (hM : M.Models KPi) {n} (p : Cp_code (n + 2)) (ρ : Env M n) (x : M.Domain)
    {a y : M.Domain} (ha : M.IsOrdinal a) (hy : Cs_stage_d p (ρ.push x) a y) (hn : ∃ t, M.mem t y) :
    ∃ v, Cs_scan_d p (ρ.push x) v := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ψ : UnarySchema (n + 1) := {
    code := closedₛ .imp (.conj (KP.ord0_m .newest) (.existsE
      (.conj (binary_pred_m (cs_stage_s p).schema (fun i => .bound ⟨i.val + 2, by omega⟩) (.bound 1) .newest)
        (Formula.existsMem .newest .truth))))
      (.existsE (binary_pred_m (cs_scan_s p).schema (fun i => .bound ⟨i.val + 3, by omega⟩) (.bound 2) .newest)) }
  have hψ b : ψ.denote (ρ.push x) b ↔
      ((M.IsOrdinal b ∧ ∃ v, Cs_stage_d p (ρ.push x) b v ∧ ∃ t, M.mem t v) → ∃ v, Cs_scan_d p (ρ.push x) v) := by
    simp only [schema_eval, ψ, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true,
      KP.ord0_sat_l hKP, binary_pred_sat_l, cs_stage_sat_l hKP, cs_scan_sat_l hKP]
    rfl
  apply (hψ a).mp ((KPi.models_iff_l.mp hM).2 ψ (ρ.push x) ?_ a) ⟨ha, y, hy, hn⟩
  intro b ih
  apply (hψ b).mpr
  rintro ⟨hb, v, hv, hn⟩
  classical
  by_cases hl : ∃ c, M.mem c b ∧ ∃ w, Cs_stage_d p (ρ.push x) c w ∧ ∃ t, M.mem t w
  · obtain_dep ⟨c, hc, w, hw, ht⟩ := hl
    exact (hψ c).mp (ih c hc) ⟨hb.mem hc, w, hw, ht⟩
  · obtain_dep ⟨e, he⟩ := KP.exists_empty hKP
    refine_pack ⟨v, b, e, hb, he, hv, hn, fun c hc => ?_⟩
    obtain_dep ⟨w, hw⟩ := cs_stage_total_l hM p (ρ.push x) c
    have hwe : w = e := hKP.1.eq_of_same_members w e
      (fun t => iff_of_false (fun ht => hl ⟨c, hc, w, hw, t, ht⟩) (he t))
    exact hwe ▸ hw

theorem cs_eval_exists_l (hM : M.Models KPi) {n} (p : Cs_code (n + 1)) (ρ : Env M n) (x : M.Domain)
    {a y : M.Domain} (ha : M.IsOrdinal a) (hy : Cs_stage_d p.step (ρ.push x) a y) (hn : ∃ t, M.mem t y) :
    ∃ v, Cs_eval_d p (ρ.push x) v := by
  obtain_dep ⟨z, hz⟩ := cs_scan_exists_l hM p.step ρ x ha hy hn
  obtain_dep ⟨v, hv⟩ := KP.exists_union (KPi.models_iff_l.mp hM).1 z
  exact ⟨v, z, hz, hv⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_SearchTotal

section _merged_2_Delta1
/-! # Δ₁ 定义到内部搜索程序

每层同时运行正、反 Σ₁ 矩阵的有界验证。找到正见证返回 {1}，找到反见证
返回 {0}，尚无见证则返回 ∅。搜索取首个非空返回值之并，得到布尔结果。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

structure D1_pair (n : Nat) where
  pos : S1_binary n
  neg : S1_binary n

noncomputable def D1_compl_d {n} (d : D1_pair n) : Prop :=
  ∀ (ρ : Env M n) x y, d.pos.schema.denote ρ x y ↔ ¬ d.neg.schema.denote ρ x y

noncomputable def cd_basic_l {n} (p : Cp_code (n + 1)) : D1_pair n := ⟨cp_graph_s p, cp_negative_s p⟩

theorem cd_basic_compl_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) : D1_compl_d (M := M) (cd_basic_l p) := by
  intro ρ x y
  change (cp_graph_s p).schema.denote ρ x y ↔ ¬ (cp_negative_s p).schema.denote ρ x y
  rw [cp_graph_sat_l hKP, cp_negative_sat_l hKP]
  exact Classical.not_not.symm

noncomputable def Cd_seen_d {n} (φ : S1_binary n) (ρ : Env M n) (x y A : M.Domain) : Prop :=
  ∃ w, M.mem w A ∧ φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w

noncomputable def cd_test_s {n} (d : D1_pair n) : Delta0UnarySchema (n + 3) where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .disj (.conj (Formula.existsMem .newest .truth) (Formula.existsMem (.bound 1)
    (d.pos.matrix_m (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 4) (.bound 3) .newest)))
    (.conj (Formula.forallMem .newest .falsum) (Formula.existsMem (.bound 1)
      (d.neg.matrix_m (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 4) (.bound 3) .newest)))
  delta0 := deltaₛ .disj (.conj (.existsMem _ .truth) (.existsMem _ (d.pos.matrix.delta0.bind_l _)))
    (.conj (.forallMem _ .falsum) (.existsMem _ (d.neg.matrix.delta0.bind_l _)))

theorem cd_test_sat_l {n} (d : D1_pair n) (ρ : Env M n) (x y A t : M.Domain) :
    (cd_test_s d).toUnarySchema.denote (((ρ.push x).push y).push A) t ↔
      ((∃ z, M.mem z t) ∧ Cd_seen_d d.pos ρ x y A) ∨ ((∀ z, ¬ M.mem z t) ∧ Cd_seen_d d.neg ρ x y A) := by
  simp only [schema_read, cd_test_s, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_truth_iff,
    Formula.satisfies_falsum_iff, S1_binary.matrix_sat_l, and_true]
  rfl

noncomputable def cd_compile_l {n} (d : D1_pair n) : Cs_code (n + 2) :=
  ⟨cp_filter_l (cp_pair_l .zero cp_one_l) (cp_delta_l (cd_test_s d))⟩

theorem cd_step_spec_l (hKP : M.Models KP) {n} (d : D1_pair n) (ρ : Env M n) (x y A B : M.Domain)
    (hB : Cp_eval_d (cd_compile_l d).step (((ρ.push x).push y).push A) B) :
    ∃ e o, (∀ t, ¬ M.mem t e) ∧ (∀ t, M.mem t o ↔ t = e) ∧
      ∀ t, M.mem t B ↔ (t = o ∧ Cd_seen_d d.pos ρ x y A) ∨ (t = e ∧ Cd_seen_d d.neg ρ x y A) := by
  let η := ((ρ.push x).push y).push A
  obtain_dep ⟨e, he⟩ := KP.exists_empty hKP
  obtain_dep ⟨o, ho⟩ := KP.exists_pair hKP e e
  have hz : Cp_eval_d .zero η e := he
  have hOne : Cp_eval_d cp_one_l η o := (cp_pair_iff_l hKP hz hz o).mpr ho
  obtain_dep ⟨D, hD⟩ := KP.exists_pair hKP e o
  have hs := (cp_pair_iff_l hKP hz hOne D).mpr hD
  have hb := (cp_filter_iff_l hKP hs (fun t _ v hv => cp_delta_correct_l hKP (cd_test_s d) η t v |>.mp hv) B).mp hB
  have hn : ∃ t, M.mem t o := ⟨e, (ho e).mpr (Or.inl rfl)⟩
  refine ⟨e, o, he, fun t => (ho t).trans ⟨fun h => h.elim id id, Or.inl⟩, fun t => ?_⟩
  rw [hb t, hD t, cd_test_sat_l]
  constructor
  · rintro ⟨ht, hp | hq⟩
    · exact Or.inl ⟨ht.elim (fun h => (hp.1.elim (fun z hz => he z (h ▸ hz))).elim) id, hp.2⟩
    · exact Or.inr ⟨ht.elim id (fun h => (hn.elim (fun z hz => hq.1 z (h.symm ▸ hz))).elim), hq.2⟩
  · rintro (⟨ht, hp⟩ | ⟨ht, hq⟩)
    · exact ⟨Or.inr ht, Or.inl ⟨ht.symm ▸ hn, hp⟩⟩
    · exact ⟨Or.inl ht, Or.inr ⟨ht.symm ▸ he, hq⟩⟩

theorem cd_eval_sound_l (hKP : M.Models KP) {n} (d : D1_pair n) (ρ : Env M n) (x y : M.Domain)
    (hc : d.pos.schema.denote ρ x y ↔ ¬ d.neg.schema.denote ρ x y) {v : M.Domain}
    (hv : Cs_eval_d (cd_compile_l d) ((ρ.push x).push y) v) : Cp_bit_d (d.pos.schema.denote ρ x y) v := by
  obtain_dep ⟨B, ⟨a, _, _, _, ⟨A, _, hA⟩, hn, _⟩, hv⟩ := hv
  obtain_dep ⟨e, o, he, ho, hB⟩ := cd_step_spec_l hKP d ρ x y A B hA
  have pos : Cd_seen_d d.pos ρ x y A → d.pos.schema.denote ρ x y :=
    fun ⟨w, _, hw⟩ => (d.pos.sat_l ρ x y).mpr ⟨w, hw⟩
  have neg : Cd_seen_d d.neg ρ x y A → ¬ d.pos.schema.denote ρ x y :=
    fun ⟨w, _, hw⟩ hp => hc.mp hp ((d.neg.sat_l ρ x y).mpr ⟨w, hw⟩)
  intro t
  rw [hv t]
  constructor
  · rintro ⟨z, hz, ht⟩
    rcases (hB z).mp hz with ⟨hz, hp⟩ | ⟨hz, hq⟩
    · have ht := (ho t).mp (hz ▸ ht)
      exact ⟨ht.symm ▸ he, pos hp⟩
    · exact (he t (hz ▸ ht)).elim
  · rintro ⟨ht, hp⟩
    obtain_dep ⟨z, hz⟩ := hn
    have hpos : Cd_seen_d d.pos ρ x y A := ((hB z).mp hz).elim And.right (fun h => (neg h.2 hp).elim)
    exact ⟨o, (hB o).mpr (Or.inl ⟨rfl, hpos⟩), (ho t).mpr
      (hKP.1.eq_of_same_members t e (fun z => iff_of_false (ht z) (he z)))⟩

theorem cd_eval_total_l (hM : M.Models KPi) (hVL : M.SatisfiesSentence Axioms.vl_axiom) {n}
    (d : D1_pair n) (ρ : Env M n) (x y : M.Domain)
    (hc : d.pos.schema.denote ρ x y ↔ ¬ d.neg.schema.denote ρ x y) :
    ∃ v, Cs_eval_d (cd_compile_l d) ((ρ.push x).push y) v := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [Structure.satisfiesSentence_iff] at hVL
  have hL := (vl_sat_l hKP ρ.free).mp (hVL ρ.free)
  have hit : ∃ w, d.pos.matrix.toUnarySchema.denote ((ρ.push x).push y) w ∨
      d.neg.matrix.toUnarySchema.denote ((ρ.push x).push y) w := by
    classical
    by_cases hp : d.pos.schema.denote ρ x y
    · exact ((d.pos.sat_l ρ x y).mp hp).imp (fun _ hw => Or.inl hw)
    · have hq := Classical.not_not.mp (fun hq => hp (hc.mpr hq))
      exact ((d.neg.sat_l ρ x y).mp hq).imp (fun _ hw => Or.inr hw)
  obtain_dep ⟨w, hw⟩ := hit
  obtain_dep ⟨a, A, ha, hwA⟩ := hL w
  obtain_dep ⟨B, hB⟩ := cp_eval_total_l hKP (cd_compile_l d).step (((ρ.push x).push y).push A)
  obtain_dep ⟨e, o, _, _, hb⟩ := cd_step_spec_l hKP d ρ x y A B hB
  apply cs_eval_exists_l hM (cd_compile_l d) (ρ.push x) y ha.1 ⟨A, ha.2, hB⟩
  exact hw.elim (fun hp => ⟨o, (hb o).mpr (Or.inl ⟨rfl, w, hwA, hp⟩)⟩)
    (fun hq => ⟨e, (hb e).mpr (Or.inr ⟨rfl, w, hwA, hq⟩)⟩)

/-- Δ₁ 的正反见证编译为总判定；正确性含所有输出的反向刻画。 -/
theorem cd_eval_iff_l (hM : M.Models KPi) (hVL : M.SatisfiesSentence Axioms.vl_axiom) {n}
    (d : D1_pair n) (ρ : Env M n) (x y : M.Domain)
    (hc : d.pos.schema.denote ρ x y ↔ ¬ d.neg.schema.denote ρ x y) (v : M.Domain) :
    Cs_eval_d (cd_compile_l d) ((ρ.push x).push y) v ↔ Cp_bit_d (d.pos.schema.denote ρ x y) v := by
  let hKP := (KPi.models_iff_l.mp hM).1
  refine ⟨cd_eval_sound_l hKP d ρ x y hc, fun hv => ?_⟩
  obtain_dep ⟨z, hz⟩ := cd_eval_total_l hM hVL d ρ x y hc
  exact hKP.1.eq_of_same_members z v (fun t => (cd_eval_sound_l hKP d ρ x y hc hz t).trans (hv t).symm) ▸ hz

/-- 已构造的 Jensen 模型与基础程序图给出无需额外接口假设的实例。 -/
theorem cd_basic_in_j_l (hM : M.Models KPi) {n} (p : Cp_code (n + 1)) (ρ : Env (l_model_l hM) n)
    (x y v : (l_model_l hM).Domain) :
    Cs_eval_d (cd_compile_l (cd_basic_l p)) ((ρ.push x).push y) v ↔ Cp_bit_d (Cp_eval_d p (ρ.push x) y) v := by
  have h := cd_eval_iff_l (l_model_kpi_l hM) (l_model_vl_l hM) (cd_basic_l p) ρ x y
    (cd_basic_compl_l (l_model_kp_l hM) p ρ x y) v
  simpa only [cd_basic_l, cp_graph_sat_l (l_model_kp_l hM)] using h

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Delta1
