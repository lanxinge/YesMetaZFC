import YesMetaZFC.SetTheory.InnerModel.Order.InitialSigma1
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Definitional.Project.GlobalOrder

section _merged_0_Global
/-! # 逐层 Jensen 序的全局序律与 Δ₁ 判定

有限参数及任意模型内 L 对象集合都有真实 J 层界。该层的已证良序给出全局
三歧性和最小元；相等或反向比较提供互补的 Σ₁ 定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Js_less_syntax_d / js_less_m (x y) in M satisfies js_less_anchor_read_l :=
  ⟪binary_pred_anchor_l[js_less_s.schema] (rowₛ[], x, y, x)⟫
theorem js_less_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (x y : Term n) :
    Formula.satisfies ρ (js_less_m x y) ↔ Js_lt_d (x.eval ρ) (y.eval ρ) := by
  rw [js_less_m, binary_pred_sat_l, js_less_sat_l hKP]

theorem js_domain_l (hM : M.Models KPi) {x y : M.Domain} (h : Js_lt_d x y) : L_d x ∧ L_d y := by
  obtain_dep ⟨a, U, R, ha, hu, hx, hy, _⟩ := h
  have hU := (js_value_constructible_l hM ha hu).1
  exact ⟨l_transitive_l hM hU hx, l_transitive_l hM hU hy⟩

theorem js_irrefl_l (hM : M.Models KPi) (x : M.Domain) : ¬ Js_lt_d x x := by
  rintro ⟨a, U, R, ha, hu, hx, _, hxx⟩
  exact (js_coherence_l hM ha hu).2.1.linear.2.1.1 x hx hxx

theorem js_trans_l (hM : M.Models KPi) {x y z : M.Domain} (hxy : Js_lt_d x y) (hyz : Js_lt_d y z) : Js_lt_d x z := by
  obtain_dep ⟨a, U, R, ha, hu, hy, hz, hyz⟩ := hyz
  have hx := js_less_initial_l hM ha hu hy hxy
  exact (js_less_at_l hM ha hu hx hz).mpr ((js_coherence_l hM ha hu).2.1.linear.2.1.2 x hx y hy z hz
    ((js_less_at_l hM ha hu hx hy).mp hxy) hyz)

theorem js_compare_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : L_d y) :
    x = y ∨ Js_lt_d x y ∨ Js_lt_d y x := by
  obtain_dep ⟨a, U, ha, hU⟩ := l_finite_bound_l hM (n := 2) (Fin.cases x (fun _ => y)) (Fin.cases hx (fun _ => hy))
  obtain_dep ⟨R, ho, hr, _⟩ := jh_local_wellorder_l hM ha.1 ha.2
  exact (ho.linear.2.2 x (hU 0) y (hU 1)).elim
    (fun he => Or.inl ((KPi.models_iff_l.mp hM).1.1.eq_of_same_members x y he))
    (fun h => Or.inr (h.imp ((hr x y (hU 0) (hU 1)).mpr) ((hr y x (hU 1) (hU 0)).mpr)))

theorem js_min_l (hM : M.Models KPi) {X : M.Domain} (hX : ∀ x, M.mem x X → L_d x)
    (hn : ∃ x, M.mem x X) : Po_min_d Js_lt_d X := by
  obtain_dep ⟨a, U, ha, hU⟩ := l_bound_l hM hX
  obtain_dep ⟨R, ho, hr, _⟩ := jh_local_wellorder_l hM ha.1 ha.2
  obtain_dep ⟨x, hx, hm⟩ := ho.least X hU hn
  exact ⟨x, hx, fun y hy => (hm y hy).elim
    (fun he => Or.inl ((KPi.models_iff_l.mp hM).1.1.eq_of_same_members x y he))
    (fun h => Or.inr ((hr x y (hU x hx) (hU y hy)).mpr h))⟩

noncomputable def js_not_less_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .disj (Formula.extensionalEq (.bound 2) (.bound 1)) (js_less_s.matrix_m Fin.elim0 (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .disj (.atom _ _ _) (js_less_s.matrix.delta0.bind_l _) }

theorem js_not_less_sat_l (hE : Extensional M) (ρ : Env M 0) (x y : M.Domain) :
    js_not_less_s.schema.denote ρ x y ↔ x = y ∨ js_less_s.schema.denote ρ y x := by
  have matrix T : Formula.satisfies (((ρ.push x).push y).push T)
      (js_less_s.matrix_m Fin.elim0 (.bound 1) (.bound 2) .newest) ↔
      js_less_s.matrix.toUnarySchema.denote ((ρ.push y).push x) T := by
    rw [S1_binary.matrix_sat_l]
    exact Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) js_less_s.matrix.code)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [S1_binary.sat_l, S1_binary.sat_l]
  simp only [schema_read, js_not_less_s, Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hE]
  change (∃ T, x = y ∨ Formula.satisfies (((ρ.push x).push y).push T)
    (js_less_s.matrix_m Fin.elim0 (.bound 1) (.bound 2) .newest)) ↔ _
  simp only [matrix]
  exact ⟨fun ⟨T, h⟩ => h.elim Or.inl (fun h => Or.inr ⟨T, h⟩),
    fun h => h.elim (fun he => ⟨x, Or.inl he⟩) (fun ⟨T, h⟩ => ⟨T, Or.inr h⟩)⟩

theorem js_delta1_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : L_d y) (ρ : Env M 0) :
    js_less_s.schema.denote ρ x y ↔ ¬ js_not_less_s.schema.denote ρ x y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [js_not_less_sat_l hKP.1, js_less_sat_l hKP, js_less_sat_l hKP]
  constructor
  · intro h g; rcases g with he | g
    · subst y; exact js_irrefl_l hM x h
    · exact js_irrefl_l hM x (js_trans_l hM h g)
  · intro hn
    exact (js_compare_l hM hx hy).elim (fun h => (hn (Or.inl h)).elim)
      (fun h => h.elim id (fun h => (hn (Or.inr h)).elim))

/-- 正反同一对 Σ₁ 公式在每个 J 层内互补。 -/
theorem jh_local_delta1_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a) (h : Jh_value_d a C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 0) (x y : (rt_model_l C hn).Domain) :
    js_less_s.schema.denote ρ x y ↔ ¬ js_not_less_s.schema.denote ρ x y := by
  rw [js_not_less_sat_l (rt_model_ext_l (KPi.models_iff_l.mp hM).1.1 (jh_value_transitive_l hM h) hn),
    jh_local_sigma1_l hM ha h, jh_local_sigma1_l hM ha h]
  constructor
  · intro hxy g; rcases g with he | g
    · subst y; exact js_irrefl_l hM x.val hxy
    · exact js_irrefl_l hM x.val (js_trans_l hM hxy g)
  · intro hn
    rcases js_compare_l hM ⟨a, C, ⟨ha, h⟩, x.property⟩ ⟨a, C, ⟨ha, h⟩, y.property⟩ with he | hxy | hyx
    · exact (hn (Or.inl (Subtype.ext he))).elim
    · exact hxy
    · exact (hn (Or.inr hyx)).elim

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Global

section _merged_1_Internal
/-! # Jensen 序及初段函数的模型内部化

比较的向上绝对性来自真实 Σ₁ 证书，反向由内部三歧性确定。初段图的反向
绝对性用内部实际初段及背景唯一性，不在 J 中假定新的正确性或反射公理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem js_l_absolute_l (hM : M.Models KPi) (x y : (l_model_l hM).Domain) :
    Js_lt_d (M := l_model_l hM) x y ↔ Js_lt_d (M := M) x.val y.val := by
  have up (x y : (l_model_l hM).Domain) (h : Js_lt_d (M := l_model_l hM) x y) : Js_lt_d (M := M) x.val y.val :=
    (js_less_sat_l (KPi.models_iff_l.mp hM).1 _ x.val y.val).mp
      (l_sigma1_up_l hM js_less_s (js_env_l x) ((js_less_sat_l (l_model_kp_l hM) _ x y).mpr h))
  refine ⟨up x y, fun h => ?_⟩
  rcases js_compare_l (l_model_kpi_l hM) (l_internal_constructible_l hM x) (l_internal_constructible_l hM y) with he | he | he
  · subst y; exact (js_irrefl_l hM x.val h).elim
  · exact he
  · exact (js_irrefl_l hM x.val (js_trans_l hM h (up y x he))).elim

theorem js_initial_l_absolute_l (hM : M.Models KPi) (x I : (l_model_l hM).Domain) :
    Js_initial_d (M := l_model_l hM) x I ↔ Js_initial_d (M := M) x.val I.val := by
  have up (I : (l_model_l hM).Domain) (h : Js_initial_d (M := l_model_l hM) x I) : Js_initial_d (M := M) x.val I.val :=
    (js_initial_sat_l hM _ x.val I.val).mp
      (l_sigma1_up_l hM js_initial_s (js_env_l x) ((js_initial_sat_l (l_model_kpi_l hM) _ x I).mpr h))
  refine ⟨up I, fun hi => ?_⟩
  obtain_dep ⟨K, _, hk⟩ := js_initial_exists_l (l_model_kpi_l hM) (l_internal_constructible_l hM x)
  have eq : I = K := Subtype.ext (js_initial_unique_l (KPi.models_iff_l.mp hM).1.1 hi (up K hk))
  subst I
  exact hk

set_predicate Js_initial_syntax_d / js_initial_m (x I) in M satisfies js_initial_anchor_read_l :=
  ⟪binary_pred_anchor_l[js_initial_s.schema] (rowₛ[], x, I, x)⟫
theorem js_initial_formula_l (hM : M.Models KPi) {n} (ρ : Env M n) (x I : Term n) :
    Formula.satisfies ρ (js_initial_m x I) ↔ Js_initial_d (x.eval ρ) (I.eval ρ) := by
  rw [js_initial_m, binary_pred_sat_l, js_initial_sat_l hM]

theorem js_rel_sat_l (hM : M.Models KPi) {n} (ρ : Env (l_model_l hM) n) (x y : Term n) :
    Formula.satisfies (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) (l_rel_m (js_less_m x y)) ↔
      Js_lt_d (M := M) (x.eval ρ).val (y.eval ρ).val :=
  (l_rel_sat_l hM (js_less_m x y) ρ).symm.trans
    ((js_less_formula_l (l_model_kp_l hM) ρ x y).trans (js_l_absolute_l hM (x.eval ρ) (y.eval ρ)))

theorem js_initial_rel_sat_l (hM : M.Models KPi) {n} (ρ : Env (l_model_l hM) n) (x I : Term n) :
    Formula.satisfies (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) (l_rel_m (js_initial_m x I)) ↔
      Js_initial_d (M := M) (x.eval ρ).val (I.eval ρ).val :=
  (l_rel_sat_l hM (js_initial_m x I) ρ).symm.trans
    ((js_initial_formula_l (l_model_kpi_l hM) ρ x I).trans (js_initial_l_absolute_l hM (x.eval ρ) (I.eval ρ)))

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Internal

section _merged_2_Statement
/-! # 原对象语言中的 Jensen 全局良序

同一句子在 KPi + V=L、实际 Jensen 内模型和每个非空原 J 层中成立。
单层证明直接使用层内定义及初段闭包，不假定该层满足 KPi。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def js_universe_s : Sentence := gw_sentence_s js_less_s.schema

theorem js_universe_l (hM : M.Models KPi) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    M.SatisfiesSentence js_universe_s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l (KPi.models_iff_l.mp hM).1 f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL f)
  apply (gw_sentence_sat_l (KPi.models_iff_l.mp hM).1.1 js_less_s.schema ⟨Fin.elim0, f⟩).mpr
  simp only [Gw_order_d, js_less_sat_l (KPi.models_iff_l.mp hM).1]
  exact ⟨js_irrefl_l hM, fun _ _ _ h g => js_trans_l hM h g,
    fun x y => js_compare_l hM (all x) (all y), fun X hn => js_min_l hM (fun x _ => all x) hn,
    fun x => (js_initial_exists_l hM (all x)).imp (fun _ h => h.2.2)⟩

theorem js_l_model_l (hM : M.Models KPi) : (l_model_l hM).SatisfiesSentence js_universe_s :=
  js_universe_l (l_model_kpi_l hM) (l_model_vl_l hM)

/-- 每个非空 J 层自身满足同一原语言的全局良序句子，包括初段集合性。 -/
theorem jh_order_model_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a) (h : Jh_value_d a C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) : (rt_model_l C hn).SatisfiesSentence js_universe_s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env (rt_model_l C hn) 0 := ⟨Fin.elim0, f⟩
  have ht := jh_value_transitive_l hM h
  have denote x y := jh_local_sigma1_l hM ha h hn ρ x y
  have all (x : (rt_model_l C hn).Domain) : L_d x.val := ⟨a, C, ⟨ha, h⟩, x.property⟩
  apply (gw_sentence_sat_l (rt_model_ext_l (KPi.models_iff_l.mp hM).1.1 ht hn) js_less_s.schema ρ).mpr
  refine ⟨fun x hx => js_irrefl_l hM x.val ((denote x x).mp hx),
    fun x y z hxy hyz => (denote x z).mpr (js_trans_l hM ((denote x y).mp hxy) ((denote y z).mp hyz)),
    ?_, ?_, ?_⟩
  · intro x y
    exact (js_compare_l hM (all x) (all y)).elim (fun he => Or.inl (Subtype.ext he))
      (fun h => Or.inr (h.imp (denote x y).mpr (denote y x).mpr))
  · intro X hX
    obtain_dep ⟨m, hm, hmin⟩ := js_min_l hM (X := X.val)
      (fun y hy => ⟨a, C, ⟨ha, h⟩, ht X.val X.property y hy⟩) (hX.elim fun x hx => ⟨x.val, hx⟩)
    let x : (rt_model_l C hn).Domain := ⟨m, ht X.val X.property m hm⟩
    exact ⟨x, hm, fun y hy => (hmin y.val hy).elim (fun he => Or.inl (Subtype.ext he))
      (fun hxy => Or.inr ((denote x y).mpr hxy))⟩
  · intro x
    obtain_dep ⟨I, hIC, hi⟩ := jh_initial_in_l hM ha h x.property
    exact ⟨⟨I, hIC⟩, fun y => (hi.2 y.val).trans (denote y x).symm⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Statement
