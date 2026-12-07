import YesMetaZFC.SetTheory.InnerModel.Jensen.Model
import YesMetaZFC.SetTheory.Axioms.Constructible

section _merged_0_Relativization
/-! # 原公式在 J 中的解释与成员归纳

量词逐项限制到已定义的 J 类；定义原子通过成员满嵌入保持。
将内部归纳前提翻译回背景的实际公式，得到 J 自身的 KPi 实例。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def l_rel_m : {n : Nat} → Formula 1 n → Formula 1 n
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => .mem s t
  | _, .atom r hr ts => .atom r hr ts
  | _, .neg φ => .neg (l_rel_m φ)
  | _, .conj φ ψ => .conj (l_rel_m φ) (l_rel_m ψ)
  | _, .disj φ ψ => .disj (l_rel_m φ) (l_rel_m ψ)
  | _, .imp φ ψ => .imp (l_rel_m φ) (l_rel_m ψ)
  | _, .iff φ ψ => .iff (l_rel_m φ) (l_rel_m ψ)
  | _, .forallE φ => .forallE (.imp (l_m .newest) (l_rel_m φ))
  | _, .existsE φ => .existsE (.conj (l_m .newest) (l_rel_m φ))

@[simp] theorem l_rel_closed_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) : (l_rel_m φ).FreeClosed := by
  induction φ <;> simp_all -implicitDefEqProofs [l_rel_m, Definitional.Formula.FreeClosed]

theorem l_rel_sat_l (hM : M.Models KPi) {n} (φ : Formula 1 n) (ρ : Env (l_model_l hM) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) (l_rel_m φ) := by
  induction φ with
  | falsum => simp only [l_rel_m, Formula.satisfies_falsum_iff]
  | truth => simp only [l_rel_m, Formula.satisfies_truth_iff]
  | mem s t => exact l_model_delta_l hM (.mem s t) ρ
  | atom r hr ts => exact l_model_delta_l hM (.atom r hr ts) ρ
  | neg φ ih => simpa only [l_rel_m, Formula.satisfies_neg_iff] using not_congr (ih ρ)
  | conj φ ψ ih jh => simpa only [l_rel_m, Formula.satisfies_conj_iff] using and_congr (ih ρ) (jh ρ)
  | disj φ ψ ih jh => simpa only [l_rel_m, Formula.satisfies_disj_iff] using or_congr (ih ρ) (jh ρ)
  | imp φ ψ ih jh => simpa only [l_rel_m, Formula.satisfies_imp_iff] using imp_congr (ih ρ) (jh ρ)
  | iff φ ψ ih jh => simpa only [l_rel_m, Formula.satisfies_iff_iff] using iff_congr (ih ρ) (jh ρ)
  | forallE φ ih =>
    simp only [l_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      l_sat_l (KPi.models_iff_l.mp hM).1, Definitional.Term.eval_newest]
    have tr (x : (l_model_l hM).Domain) : Formula.satisfies (ρ.push x) φ ↔
        Formula.satisfies ((image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ).push x.val) (l_rel_m φ) := by
      have h := ih (ρ.push x)
      rw [image_env_push_l (M := l_model_l hM) (N := M) Subtype.val ρ x] at h
      exact h
    exact ⟨fun h x hx => (tr ⟨x, hx⟩).mp (h ⟨x, hx⟩), fun h x => (tr x).mpr (h x.val x.property)⟩
  | existsE φ ih =>
    simp only [l_rel_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      l_sat_l (KPi.models_iff_l.mp hM).1, Definitional.Term.eval_newest]
    have tr (x : (l_model_l hM).Domain) : Formula.satisfies (ρ.push x) φ ↔
        Formula.satisfies ((image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ).push x.val) (l_rel_m φ) := by
      have h := ih (ρ.push x)
      rw [image_env_push_l (M := l_model_l hM) (N := M) Subtype.val ρ x] at h
      exact h
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, (tr x).mp hx⟩,
      fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, (tr ⟨x, hx⟩).mpr hp⟩⟩

theorem l_model_kpi_l (hM : M.Models KPi) : (l_model_l hM).Models KPi := by
  refine KPi.models_iff_l.mpr ⟨l_model_kp_l hM, ?_⟩
  intro n φ ρ step x
  let η := image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ
  let ψ : UnarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, φ.code.closed]] .imp (l_m .newest) (l_rel_m φ.code.erase) }
  have hψ a : ψ.denote η a ↔ (L_d a → Formula.satisfies (η.push a) (l_rel_m φ.code.erase)) := by
    simp only [schema_eval, ψ, Formula.satisfies_imp_iff,
      l_sat_l (KPi.models_iff_l.mp hM).1, Definitional.Term.eval_newest]
  have tr (z : (l_model_l hM).Domain) : φ.denote ρ z ↔ Formula.satisfies (η.push z.val) (l_rel_m φ.code.erase) := by
    have h := l_rel_sat_l hM φ.code.erase (ρ.push z)
    rw [image_env_push_l (M := l_model_l hM) (N := M) Subtype.val ρ z] at h
    exact (UnarySchema.denote_iff φ ρ z).trans h
  apply (tr x).mpr
  apply (hψ x.val).mp ((KPi.models_iff_l.mp hM).2 ψ η ?_ x.val) x.property
  intro a ih
  apply (hψ a).mpr
  intro ha
  let z : (l_model_l hM).Domain := ⟨a, ha⟩
  exact (tr z).mp (step z (fun y hy => (tr y).mpr ((hψ y.val).mp (ih y.val hy) y.property)))

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Relativization

section _merged_1_Constructibility
/-! # J 的内部层级识别与可构造公理

J 已经是 KPi 模型，故它自行产生递归证书。证书的 Σ₁ 向上绝对性及背景
递归唯一性将内部层与背景层识别，最后得到原句子 V=L 的模型性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem l_sigma1_up_l (hM : M.Models KPi) {n} (φ : S1_binary n) (ρ : Env (l_model_l hM) n)
    {x y : (l_model_l hM).Domain} (h : φ.schema.denote ρ x y) :
    φ.schema.denote (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) x.val y.val := by
  obtain_dep ⟨w, hw⟩ := (φ.sat_l ρ x y).mp h
  have h := (l_model_delta_l hM φ.matrix.delta0 (((ρ.push x).push y).push w)).mp
    ((UnarySchema.denote_iff φ.matrix.toUnarySchema ((ρ.push x).push y) w).mp hw)
  rw [image_env_push_l (M := l_model_l hM) (N := M) Subtype.val ((ρ.push x).push y) w,
    image_env_push_l (M := l_model_l hM) (N := M) Subtype.val (ρ.push x) y,
    image_env_push_l (M := l_model_l hM) (N := M) Subtype.val ρ x] at h
  exact (φ.sat_l _ x.val y.val).mpr ⟨w.val,
    (UnarySchema.denote_iff φ.matrix.toUnarySchema _ w.val).mpr h⟩

theorem l_jh_value_up_l (hM : M.Models KPi) {a Y : (l_model_l hM).Domain}
    (hy : Jh_value_d (M := l_model_l hM) a Y) : Jh_value_d (M := M) a.val Y.val := by
  have h := l_sigma1_up_l hM (rc_value_s jh_op_s) (jh_env_l a) hy
  exact (Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s jh_op_s).schema.code)
    (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))).mp h

/-- J 内外对序数的判断一致；此处使用已证明的两个 KP 实例。 -/
theorem l_ordinal_iff_l (hM : M.Models KPi) (a : (l_model_l hM).Domain) :
    (l_model_l hM).IsOrdinal a ↔ M.IsOrdinal a.val := by
  let ρ := (jh_env_l a).push a
  exact (KP.ord0_sat_l (l_model_kp_l hM) ρ .newest).symm.trans
    ((l_model_delta_l hM (KP.ord0_delta_l .newest) ρ).trans
      (KP.ord0_sat_l (KPi.models_iff_l.mp hM).1 _ .newest))

/-- 双向识别内部 J 层，包含非标准序数和非标准递归历史。 -/
theorem l_jh_value_iff_l (hM : M.Models KPi) (a Y : (l_model_l hM).Domain) :
    Jh_value_d (M := l_model_l hM) a Y ↔ Jh_value_d (M := M) a.val Y.val := by
  refine ⟨l_jh_value_up_l hM, fun hy => ?_⟩
  obtain_dep ⟨Z, hz⟩ := jh_value_exists_l (l_model_kpi_l hM) a
  have he : Y = Z := Subtype.ext (jh_value_unique_l hM hy (l_jh_value_up_l hM hz))
  exact he.symm ▸ hz

theorem l_internal_constructible_l (hM : M.Models KPi) (x : (l_model_l hM).Domain) :
    L_d (M := l_model_l hM) x := by
  obtain_dep ⟨a, Y, ha, hx⟩ := x.property
  let b : (l_model_l hM).Domain := ⟨a, l_ordinal_l hM ha.1⟩
  let Z : (l_model_l hM).Domain := ⟨Y, l_layer_l hM ha⟩
  exact ⟨b, Z, ⟨(l_ordinal_iff_l hM b).mpr ha.1, (l_jh_value_iff_l hM b Z).mpr ha.2⟩, hx⟩

theorem vl_sat_l (hKP : M.Models KP) (f : FreeVarId → M.Domain) :
    Formula.satisfies (⟨Fin.elim0, f⟩ : Env M 0) Axioms.vl_axiom.formula ↔ ∀ x : M.Domain, L_d x := by
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  exact (Formula.satisfies_forall_iff ρ (l_m .newest)).trans
    (forall_congr' fun x => l_sat_l hKP (ρ.push x) .newest)

theorem l_model_vl_l (hM : M.Models KPi) : (l_model_l hM).SatisfiesSentence Axioms.vl_axiom := by
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (vl_sat_l (l_model_kp_l hM) f).mpr (l_internal_constructible_l hM)

/-- 任意 KPi 背景模型的 Jensen 内模型满足原演绎核中的 KP + V=L。 -/
theorem l_model_kpl_l (hM : M.Models KPi) : (l_model_l hM).Models KPL := by
  refine ⟨(l_model_kp_l hM).1, fun s hs => ?_⟩
  cases hs with
  | kp hs => exact (l_model_kp_l hM).2 s hs
  | constructible => exact l_model_vl_l hM

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Constructibility
