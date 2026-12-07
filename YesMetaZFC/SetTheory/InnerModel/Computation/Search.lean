import YesMetaZFC.SetTheory.InnerModel.Computation.Delta0
import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import YesMetaZFC.SetTheory.KP.Ordinal

section _merged_0_Sigma1
/-! # Δ₁ 程序图与 Σ₁ 见证验证的双向编译

总程序的图及其补集各有实际 Σ₁ 公式。任意 Σ₁ 矩阵编译为集合程序，
反向将接受执行及其见证编译为 Σ₁ 矩阵；这里不引入无界搜索指令。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def cp_negative_s {n} (p : Cp_code (n + 1)) : S1_binary n where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest
      (.conj (cp_cert_m p (fun i => .bound ⟨i.val + 3, by omega⟩) .newest (.bound 1))
        (.neg (Formula.extensionalEq .newest (.bound 2))))
    delta0 := deltaₛ .existsMem _ (.conj (cp_cert_delta_l ..) (.neg (.atom _ _ _))) }

theorem cp_negative_matrix_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) (ρ : Env M n) (x y T : M.Domain) :
    (cp_negative_s p).matrix.toUnarySchema.denote ((ρ.push x).push y) T ↔
      ∃ z, M.mem z T ∧ Cp_cert_d p (ρ.push x) z T ∧ z ≠ y := by
  simp only [schema_read, cp_negative_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    cp_cert_sat_l hKP, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hKP.1]
  rfl

theorem cp_negative_sat_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) (ρ : Env M n) (x y : M.Domain) :
    (cp_negative_s p).schema.denote ρ x y ↔ ¬ Cp_eval_d p (ρ.push x) y := by
  rw [S1_binary.sat_l]
  simp only [cp_negative_matrix_l hKP]
  constructor
  · rintro ⟨T, z, _, hz, hn⟩ hy
    exact hn (cp_eval_unique_l hKP.1 p _ (cp_cert_sound_l hKP.1 p _ hz) hy)
  · intro hn
    obtain_dep ⟨z, A, hz⟩ := cp_cert_total_l hKP p (ρ.push x)
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [A, z]
    exact ⟨T, z, (ht z (by simp)).2, cp_cert_mono_l p _ (ht A (by simp)).1 hz,
      fun he => hn (he ▸ cp_cert_sound_l hKP.1 p _ hz)⟩

/-- 接受指输出非空；对布尔程序恰好是输出 {∅}。 -/
noncomputable def Cp_accept_d {n} (p : Cp_code n) (ρ : Env M n) : Prop :=
  ∃ y, Cp_eval_d p ρ y ∧ ∃ t, M.mem t y

theorem cp_accept_bit_l (hKP : M.Models KP) {n} {p : Cp_code n} {ρ : Env M n} {P : Prop}
    (h : Cp_decides_d p ρ P) : Cp_accept_d p ρ ↔ P := by
  refine ⟨fun ⟨y, hy, t, ht⟩ => ((h y hy t).mp ht).2, fun hp => ?_⟩
  obtain_dep ⟨y, hy⟩ := cp_eval_total_l hKP p ρ
  obtain_dep ⟨e, he⟩ := KP.exists_empty hKP
  exact ⟨y, hy, e, (h y hy e).mpr ⟨he, hp⟩⟩

noncomputable def cp_verifier_l {n} (φ : S1_binary n) : Cp_code (n + 3) := cp_delta_l φ.matrix

theorem cp_verifier_sat_l (hKP : M.Models KP) {n} (φ : S1_binary n) (ρ : Env M n) (x y : M.Domain) :
    φ.schema.denote ρ x y ↔ ∃ w, Cp_accept_d (cp_verifier_l φ) (((ρ.push x).push y).push w) := by
  rw [S1_binary.sat_l]
  apply exists_congr; intro w
  exact (cp_accept_bit_l hKP (fun v hv => (cp_delta_correct_l hKP φ.matrix ((ρ.push x).push y) w v).mp hv)).symm

/-- 槽位依次是见证、输出、输入、参数；一个集合同时界住见证与计算证书。 -/
noncomputable def cp_witness_s {n} (p : Cp_code (n + 3)) : S1_binary n where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (cp_cert_m p (Fin.cases (.bound 1) (fun i => .bound ⟨i.val + 3, by omega⟩)) .newest (.bound 2))
        (Formula.existsMem .newest .truth)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (cp_cert_delta_l ..) (.existsMem _ .truth))) }

theorem cp_witness_matrix_l (hKP : M.Models KP) {n} (p : Cp_code (n + 3)) (ρ : Env M n) (x y T : M.Domain) :
    (cp_witness_s p).matrix.toUnarySchema.denote ((ρ.push x).push y) T ↔
      ∃ w, M.mem w T ∧ ∃ v, M.mem v T ∧ Cp_cert_d p (((ρ.push x).push y).push w) v T ∧ ∃ t, M.mem t v := by
  simp only [schema_read, cp_witness_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_truth_iff, cp_cert_sat_l hKP, cp_env_cons_l, and_true]
  rfl

theorem cp_witness_sat_l (hKP : M.Models KP) {n} (p : Cp_code (n + 3)) (ρ : Env M n) (x y : M.Domain) :
    (cp_witness_s p).schema.denote ρ x y ↔ ∃ w, Cp_accept_d p (((ρ.push x).push y).push w) := by
  rw [S1_binary.sat_l]
  simp only [cp_witness_matrix_l hKP]
  constructor
  · rintro ⟨T, w, _, v, _, hv, ht⟩
    exact ⟨w, v, cp_cert_sound_l hKP.1 p _ hv, ht⟩
  · rintro ⟨w, v, hv, hn⟩
    obtain_dep ⟨A, ha⟩ := cp_cert_complete_l hKP hv
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [A, w, v]
    exact_pack ⟨T, w, (ht w (by simp)).2, v, (ht v (by simp)).2,
      cp_cert_mono_l p _ (ht A (by simp)).1 ha, hn⟩

theorem cp_verifier_roundtrip_l (hKP : M.Models KP) {n} (φ : S1_binary n) (ρ : Env M n) (x y : M.Domain) :
    (cp_witness_s (cp_verifier_l φ)).schema.denote ρ x y ↔ φ.schema.denote ρ x y :=
  (cp_witness_sat_l hKP _ ρ x y).trans (cp_verifier_sat_l hKP φ ρ x y).symm

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Sigma1

section _merged_1_Stage
/-! # J 搜索的单步计算

第 a 步先按现有内部递归构造 Jₐ，再运行独立集合程序。Σ₁ 证书同时保存
层级递归证据与程序的中间值；阶段对象不是外部枚举或未解释的输入接口。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Cs_stage_d {n} (p : Cp_code (n + 1)) (ρ : Env M n) (a y : M.Domain) : Prop :=
  ∃ A, Jh_value_d a A ∧ Cp_eval_d p (ρ.push A) y

noncomputable def cs_stage_s {n} (p : Cp_code (n + 1)) : S1_binary n where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj ((rc_value_s jh_op_s).matrix_m Fin.elim0 (.bound 4) (.bound 1) .newest)
        (cp_cert_m p (Fin.cases (.bound 1) (fun i => .bound ⟨i.val + 5, by omega⟩)) (.bound 3) (.bound 2))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj ((rc_value_s jh_op_s).matrix.delta0.bind_l _) (cp_cert_delta_l ..))) }

theorem cs_stage_sat_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) (ρ : Env M n) (a y : M.Domain) :
    (cs_stage_s p).schema.denote ρ a y ↔ Cs_stage_d p ρ a y := by
  let φ := rc_value_s jh_op_s
  let η : Env M 0 := ⟨Fin.elim0, ρ.free⟩
  have hj A : φ.schema.denote η a A ↔ Jh_value_d a A :=
    Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) φ.schema.code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have h0 {d} (ν : Env M d) :
      (⟨fun i => (Fin.elim0 i : Term d).eval ν, ν.free⟩ : Env M 0) = ⟨Fin.elim0, ν.free⟩ := by
    rw [Env.mk.injEq]
    exact ⟨funext (fun i => Fin.elim0 i), rfl⟩
  rw [S1_binary.sat_l]
  simp only [schema_read, cs_stage_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    S1_binary.matrix_sat_l, cp_cert_sat_l hKP, cp_env_cons_l, h0]
  change (∃ T A, M.mem A T ∧ ∃ W, M.mem W T ∧
    φ.matrix_binary.toBinarySchema.denote (η.push a) A W ∧ Cp_cert_d p (ρ.push A) y T) ↔ _
  constructor
  · rintro ⟨T, A, _, W, _, hw, hy⟩
    exact ⟨A, (hj A).mp ((φ.sat_l η a A).mpr ⟨W, hw⟩), cp_cert_sound_l hKP.1 p _ hy⟩
  · rintro ⟨A, ha, hy⟩
    obtain_dep ⟨W, hw⟩ := (φ.sat_l η a A).mp ((hj A).mpr ha)
    obtain_dep ⟨B, hb⟩ := cp_cert_complete_l hKP hy
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [A, W, B]
    exact_pack ⟨T, A, (ht A (by simp)).2, W, (ht W (by simp)).2, hw, cp_cert_mono_l p _ (ht B (by simp)).1 hb⟩

theorem cs_stage_total_l (hM : M.Models KPi) {n} (p : Cp_code (n + 1)) (ρ : Env M n) (a : M.Domain) :
    ∃ y, Cs_stage_d p ρ a y := by
  obtain_dep ⟨A, ha⟩ := jh_value_exists_l hM a
  obtain_dep ⟨y, hy⟩ := cp_eval_total_l (KPi.models_iff_l.mp hM).1 p (ρ.push A)
  exact ⟨y, A, ha, hy⟩

theorem cs_stage_unique_l (hM : M.Models KPi) {n} {p : Cp_code (n + 1)} {ρ : Env M n} {a y z : M.Domain}
    (hy : Cs_stage_d p ρ a y) (hz : Cs_stage_d p ρ a z) : y = z := by
  obtain_dep ⟨A, ha, hy⟩ := hy
  obtain_dep ⟨B, hb, hz⟩ := hz
  have he := jh_value_unique_l hM ha hb; subst B
  exact cp_eval_unique_l (KPi.models_iff_l.mp hM).1.1 p _ hy hz

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Stage

section _merged_2_Search
/-! # 内部序数搜索及其 Σ₁ 执行证书

扫描 J₀、J₁……，直至阶段程序首次返回非空集合。证书要求所有此前阶段
均实际返回空集；最后取返回集合之并。因此 {y} 表示携带输出 y 的停机状态。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

structure Cs_code (n : Nat) where
  step : Cp_code (n + 1)

noncomputable def Cs_scan_d {n} (p : Cp_code (n + 1)) (ρ : Env M n) (y : M.Domain) : Prop :=
  ∃ a e, M.IsOrdinal a ∧ (∀ t, ¬ M.mem t e) ∧ Cs_stage_d p ρ a y ∧
    (∃ t, M.mem t y) ∧ ∀ b, M.mem b a → Cs_stage_d p ρ b e

noncomputable def Cs_eval_d {n} (p : Cs_code n) (ρ : Env M n) (y : M.Domain) : Prop :=
  ∃ v, Cs_scan_d p.step ρ v ∧ M.IsUnionOf y v

noncomputable def cs_scan_s {n} (p : Cp_code (n + 2)) : S1_binary n where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (KP.ord0_m (.bound 2)) (.conj (Formula.forallMem (.bound 1) .falsum)
        (.conj ((cs_stage_s p).matrix_m (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 2) (.bound 4) .newest)
          (.conj (Formula.existsMem (.bound 4) .truth)
            (Formula.forallMem (.bound 2) (Formula.existsMem (.bound 4)
              ((cs_stage_s p).matrix_m (fun i => .bound ⟨i.val + 7, by omega⟩) (.bound 1) (.bound 3) .newest)))))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (KP.ord0_delta_l _)
      (.conj (.forallMem _ .falsum) (.conj ((cs_stage_s p).matrix.delta0.bind_l _)
        (.conj (.existsMem _ .truth) (.forallMem _ (.existsMem _ ((cs_stage_s p).matrix.delta0.bind_l _))))))))) }

theorem cs_scan_sat_l (hKP : M.Models KP) {n} (p : Cp_code (n + 2)) (ρ : Env M n) (x y : M.Domain) :
    (cs_scan_s p).schema.denote ρ x y ↔ Cs_scan_d p (ρ.push x) y := by
  let φ := cs_stage_s p
  let η := ρ.push x
  rw [S1_binary.sat_l]
  simp only [schema_read, cs_scan_s, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff,
    KP.ord0_sat_l hKP, S1_binary.matrix_sat_l, and_true]
  change (∃ T a, M.mem a T ∧ ∃ e, M.mem e T ∧ ∃ w, M.mem w T ∧ M.IsOrdinal a ∧
    (∀ t, ¬ M.mem t e) ∧ φ.matrix_binary.toBinarySchema.denote (η.push a) y w ∧
    (∃ t, M.mem t y) ∧ ∀ b, M.mem b a → ∃ v, M.mem v T ∧
      φ.matrix_binary.toBinarySchema.denote (η.push b) e v) ↔ _
  constructor
  · rintro ⟨T, a, _, e, _, w, _, ha, he, hw, hy, hb⟩
    refine_pack ⟨a, e, ha, he, (cs_stage_sat_l hKP ..).mp ((φ.sat_l η a y).mpr ⟨w, hw⟩), hy, fun b h => ?_⟩
    obtain_dep ⟨v, _, hv⟩ := hb b h
    exact (cs_stage_sat_l hKP ..).mp ((φ.sat_l η b e).mpr ⟨v, hv⟩)
  · rintro ⟨a, e, ha, he, hy, hn, hb⟩
    obtain_dep ⟨w, hw⟩ := (φ.sat_l η a y).mp ((cs_stage_sat_l hKP ..).mpr hy)
    let δ : Delta0BinarySchema (n + 2) := {
      code := closedₛ[by simp -implicitDefEqProofs] φ.matrix_m (fun i => .bound ⟨i.val + 3, by omega⟩) (.bound 1) (.bound 2) .newest
      delta0 := deltaₛ φ.matrix.delta0.bind_l _ }
    have hδ b v : δ.toBinarySchema.denote (η.push e) b v ↔
        φ.matrix_binary.toBinarySchema.denote (η.push b) e v := by
      rw [BinarySchema.denote_iff, YesMetaZFC.SetTheory.Definitional.ClosedFormula.erase_of_open, S1_binary.matrix_sat_l]; rfl
    obtain_dep ⟨B, hB⟩ := KP.collection_exists_d hKP δ (η.push e) a (fun b h =>
      ((φ.sat_l η b e).mp ((cs_stage_sat_l hKP ..).mpr (hb b h))).imp (fun v hv => (hδ b v).mpr hv))
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [a, e, w, B]
    refine_pack ⟨T, a, (ht a (by simp)).2, e, (ht e (by simp)).2, w, (ht w (by simp)).2,
      ha, he, hw, hn, fun b h => ?_⟩
    obtain_dep ⟨v, hv, hδv⟩ := hB b h
    exact ⟨v, (ht B (by simp)).1 v hv, (hδ b v).mp hδv⟩

noncomputable def cs_graph_s {n} (p : Cs_code (n + 1)) : S1_binary n := (cs_scan_s p.step).comp (S1_binary.of_delta0 {
  code := closedₛ rd_graph_m .union (.bound 1) (.bound 1) (.bound 1) .newest
  delta0 := deltaₛ rd_graph_delta_l .. })

theorem cs_graph_sat_l (hKP : M.Models KP) {n} (p : Cs_code (n + 1)) (ρ : Env M n) (x y : M.Domain) :
    (cs_graph_s p).schema.denote ρ x y ↔ Cs_eval_d p (ρ.push x) y := by
  rw [cs_graph_s, S1_binary.comp_sat_l hKP]
  simp only [cs_scan_sat_l hKP, S1_binary.of_delta0_sat_l]
  simp only [schema_eval, rd_graph_sat_l hKP]
  rfl

theorem cs_scan_unique_l (hM : M.Models KPi) {n} {p : Cp_code (n + 1)} {ρ : Env M n} {y z : M.Domain}
    (hy : Cs_scan_d p ρ y) (hz : Cs_scan_d p ρ z) : y = z := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, e, ha, he, hy, ty, hb⟩ := hy
  obtain_dep ⟨b, f, hbo, hf, hz, tz, hc⟩ := hz
  rcases Structure.IsOrdinal.trichotomy hKP.1 ha hbo (KP.difference_exists_d hKP)
    (KP.intersection_exists_d hKP a b) with h | h | h
  · have h := hKP.1.eq_of_same_members a b h; subst b
    exact cs_stage_unique_l hM hy hz
  · have h := cs_stage_unique_l hM hy (hc a h)
    exact (ty.elim (fun t ht => hf t (h ▸ ht))).elim
  · have h := cs_stage_unique_l hM hz (hb b h)
    exact (tz.elim (fun t ht => he t (h ▸ ht))).elim

theorem cs_eval_unique_l (hM : M.Models KPi) {n} {p : Cs_code n} {ρ : Env M n} {y z : M.Domain}
    (hy : Cs_eval_d p ρ y) (hz : Cs_eval_d p ρ z) : y = z := by
  obtain_dep ⟨v, hv, hy⟩ := hy
  obtain_dep ⟨w, hw, hz⟩ := hz
  have he := cs_scan_unique_l hM hv hw; subst w
  exact (KPi.models_iff_l.mp hM).1.1.eq_of_same_members y z (fun t => (hy t).trans (hz t).symm)

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Search
