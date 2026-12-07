import YesMetaZFC.SetTheory.InnerModel.ProofCode.Global.Initial
import YesMetaZFC.SetTheory.InnerModel.Jensen.Constructibility
import YesMetaZFC.SetTheory.Definitional.Project.GlobalOrder

section _merged_0_Table
/-! # L 良序的 Δ₁ 判定与集合编码良序实例 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def lo_not_lt_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .disj (Formula.extensionalEq (.bound 2) (.bound 1)) (lo_lt_s.matrix_m Fin.elim0 (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .disj (.atom _ _ _) (lo_lt_s.matrix.delta0.bind_l _) }
theorem lo_not_lt_sat_l (hM : M.Models KPi) (ρ : Env M 0) (x y : M.Domain) :
    lo_not_lt_s.schema.denote ρ x y ↔ x = y ∨ Lo_lt_d y x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, lo_not_lt_s, Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq (KPi.models_iff_l.mp hM).1.1, po_matrix_env_l lo_lt_s ρ]
  change (∃ T, x = y ∨ lo_lt_s.matrix_binary.toBinarySchema.denote (ρ.push y) x T) ↔ _
  exact ⟨fun ⟨T, h⟩ => h.elim Or.inl (fun h => Or.inr ((lo_lt_sat_l hM ρ y x).mp ((lo_lt_s.sat_l ρ y x).mpr ⟨T, h⟩))),
    fun h => h.elim (fun he => ⟨x, Or.inl he⟩) (fun h =>
      ((lo_lt_s.sat_l ρ y x).mp ((lo_lt_sat_l hM ρ y x).mpr h)).imp (fun _ h => Or.inr h))⟩

theorem lo_delta1_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : L_d y) (ρ : Env M 0) :
    lo_lt_s.schema.denote ρ x y ↔ ¬ lo_not_lt_s.schema.denote ρ x y := by
  rw [lo_lt_sat_l hM, lo_not_lt_sat_l hM]
  constructor
  · intro h g
    rcases g with rfl | g
    · exact lo_irrefl_l hM x h
    · exact lo_irrefl_l hM x (lo_trans_l hM h g)
  · intro hn
    exact (lo_compare_l hM hx hy).elim (fun h => (hn (Or.inl h)).elim) (fun h => h.elim id (fun h => (hn (Or.inr h)).elim))

noncomputable def Lo_table_d (X R : M.Domain) : Prop :=
  ∀ p, M.mem p R ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ KPair_d M p x y ∧ Lo_lt_d x y

theorem lo_table_exists_l (hM : M.Models KPi) {X : M.Domain} (hx : ∀ x, M.mem x X → L_d x) : ∃ R, Lo_table_d X R := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := (jh_env_l X).push X
  obtain ⟨P, hp⟩ := KP.kprod_exists_l hKP X X
  obtain ⟨R, hr⟩ := KP.d1_separation_l hKP (pn_pair_s lo_lt_s) (pn_pair_s lo_not_lt_s) ρ P (by
    intro p hpP
    obtain_dep ⟨x, hxX, y, hyX, hpair⟩ := (hp p).mp hpP
    rw [pn_pair_at_l hKP lo_lt_s ρ hxX hyX hpair, pn_pair_at_l hKP lo_not_lt_s ρ hxX hyX hpair]
    exact lo_delta1_l hM (hx x hxX) (hx y hyX) (jh_env_l p))
  refine ⟨R, fun p => ?_⟩
  rw [hr p, pn_pair_sat_l hKP lo_lt_s]
  simp only [lo_lt_sat_l hM]
  exact ⟨And.right, fun h => ⟨h.elim (fun x hx => hx.2.elim (fun y hy => (hp p).mpr ⟨x, hx.1, y, hy.1, hy.2.1⟩)), h⟩⟩

theorem Lo_table_d.entry_l (hKP : M.Models KP) {X R x y : M.Domain} (hr : Lo_table_d X R) :
    Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ Lo_lt_d x y := by
  constructor
  · rintro ⟨p, hp, hpR⟩
    obtain_dep ⟨a, ha, b, hb, he, h⟩ := (hr p).mp hpR
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M he hp
    exact ⟨ha, hb, h⟩
  · rintro ⟨hx, hy, h⟩
    obtain ⟨p, hp⟩ := (kp_pair_l hKP).total x y
    exact ⟨p, hp, (hr p).mpr ⟨x, hx, y, hy, hp, h⟩⟩

theorem lo_table_unique_l (hE : Extensional M) {X R S : M.Domain} (hr : Lo_table_d X R) (hs : Lo_table_d X S) : R = S :=
  hE.eq_of_same_members R S (fun p => (hr p).trans (hs p).symm)

theorem Lo_table_d.wellorder_l (hM : M.Models KPi) {X R : M.Domain} (hx : ∀ x, M.mem x X → L_d x)
    (hr : Lo_table_d X R) : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp hM).1) R X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have entry x y : M.PairMember (kp_pair_l hKP) x y R ↔ M.mem x X ∧ M.mem y X ∧ Lo_lt_d x y := hr.entry_l hKP
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain_dep ⟨x, _, y, _, hp, _⟩ := (hr p).mp hp
    exact ⟨x, y, hp⟩
  · intro x _ h; exact lo_irrefl_l hM x ((entry x x).mp h).2.2
  · intro x hxX y _ z hzX h g
    exact (entry x z).mpr ⟨hxX, hzX, lo_trans_l hM ((entry x y).mp h).2.2 ((entry y z).mp g).2.2⟩
  · intro x hxX y hyX
    rcases lo_compare_l hM (hx x hxX) (hx y hyX) with he | he | he
    · exact Or.inl (he ▸ (fun _ => Iff.rfl))
    · exact Or.inr (Or.inl ((entry x y).mpr ⟨hxX, hyX, he⟩))
    · exact Or.inr (Or.inr ((entry y x).mpr ⟨hyX, hxX, he⟩))
  · intro Y hy hn
    obtain_dep ⟨x, hxY, hm⟩ := lo_min_l hM (fun x hxY => hx x (hy x hxY)) hn
    exact ⟨x, hxY, fun y hyY => (hm y hyY).elim (fun he => Or.inl (he ▸ (fun _ => Iff.rfl)))
      (fun he => Or.inr ((entry x y).mpr ⟨hy x hxY, hy y hyY, he⟩))⟩

theorem lo_order_table_l (hM : M.Models KPi) {X : M.Domain} (hx : ∀ x, M.mem x X → L_d x) :
    ∃ R, Lo_table_d X R ∧ M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp hM).1) R X := by
  obtain ⟨R, hr⟩ := lo_table_exists_l hM hx
  exact ⟨R, hr, hr.wellorder_l hM hx⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Table

section _merged_1_Jensen
/-! # Jensen 内模型中的目标良序与绝对性

同一 Σ₁ 公式在 J 内定义全局良序及其初段函数。向上绝对性由既有的 Σ₁
解释定理提供；反方向由内部三歧性和背景不可反性推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem lo_l_compare_l (hM : M.Models KPi) (x y : (l_model_l hM).Domain) :
    x = y ∨ Lo_lt_d (M := l_model_l hM) x y ∨ Lo_lt_d (M := l_model_l hM) y x :=
  lo_compare_l (l_model_kpi_l hM) (l_internal_constructible_l hM x) (l_internal_constructible_l hM y)

theorem lo_l_absolute_l (hM : M.Models KPi) (x y : (l_model_l hM).Domain) :
    Lo_lt_d (M := l_model_l hM) x y ↔ Lo_lt_d (M := M) x.val y.val := by
  have up (x y : (l_model_l hM).Domain) (h : Lo_lt_d (M := l_model_l hM) x y) : Lo_lt_d (M := M) x.val y.val := by
    let ρ : Env (l_model_l hM) 0 := jh_env_l x
    exact (lo_lt_sat_l hM _ x.val y.val).mp
      (l_sigma1_up_l hM lo_lt_s ρ ((lo_lt_sat_l (l_model_kpi_l hM) ρ x y).mpr h))
  refine ⟨up x y, fun h => ?_⟩
  rcases lo_l_compare_l hM x y with he | he | he
  · subst y; exact (lo_irrefl_l hM x.val h).elim
  · exact he
  · exact (lo_irrefl_l hM x.val (lo_trans_l hM h (up y x he))).elim

/-- 背景中的精确对象初段本身属于 L。 -/
theorem lo_initial_in_l_l (hM : M.Models KPi) {x : M.Domain} (hx : L_d x) : ∃ Y, L_d Y ∧ Lo_initial_d x Y := by
  let a : (l_model_l hM).Domain := ⟨x, hx⟩
  obtain ⟨Y, hy⟩ := lo_initial_exists_l (l_model_kpi_l hM) (l_internal_constructible_l hM a)
  let ρ : Env (l_model_l hM) 0 := jh_env_l a
  have hp := (lo_initial_sat_l (l_model_kpi_l hM) ρ a Y).mpr hy
  have hq := l_sigma1_up_l hM lo_initial_s ρ (x := a) (y := Y) hp
  exact ⟨Y.val, Y.property, (lo_initial_sat_l hM
    (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) x Y.val).mp hq⟩

/-- J 内任意集合自动获得由统一公式定义的实际良序关系表。 -/
theorem lo_l_order_table_l (hM : M.Models KPi) (X : (l_model_l hM).Domain) :
    ∃ R, Lo_table_d (M := l_model_l hM) X R ∧
      (l_model_l hM).IsSetCodedWellOrder (kp_pair_l (l_model_kp_l hM)) R X :=
  lo_order_table_l (l_model_kpi_l hM) (fun x _ => l_internal_constructible_l hM x)

theorem lo_l_delta1_l (hM : M.Models KPi) (ρ : Env (l_model_l hM) 0) (x y : (l_model_l hM).Domain) :
    lo_lt_s.schema.denote ρ x y ↔ ¬ lo_not_lt_s.schema.denote ρ x y :=
  lo_delta1_l (l_model_kpi_l hM) (l_internal_constructible_l hM x) (l_internal_constructible_l hM y) ρ

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Jensen

section _merged_2_Statement
/-! # 原对象语言中的目标全局良序句子

固定的原 Project 句子同时表达严格线序、每个非空集合的最小元以及所有严格
初段的集合性。它是已有理论的结论，不作为新公理加入任何理论。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def lo_universe_s : Sentence := gw_sentence_s lo_lt_s.schema

theorem lo_universe_l (hM : M.Models KPi) (hVL : M.SatisfiesSentence Axioms.vl_axiom) : M.SatisfiesSentence lo_universe_s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l (KPi.models_iff_l.mp hM).1 f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL f)
  apply (gw_sentence_sat_l (KPi.models_iff_l.mp hM).1.1 lo_lt_s.schema ⟨Fin.elim0, f⟩).mpr
  simp only [Gw_order_d, lo_lt_sat_l hM]
  exact ⟨lo_irrefl_l hM, (fun _ _ _ h g => lo_trans_l hM h g),
    (fun x y => lo_compare_l hM (all x) (all y)), (fun X hn => lo_min_l hM (fun x _ => all x) hn),
    fun x => (lo_initial_exists_l hM (all x)).imp (fun _ h => h.2)⟩

/-- Jensen 模型满足已固定的原对象语言全局良序句子。 -/
theorem lo_l_model_l (hM : M.Models KPi) : (l_model_l hM).SatisfiesSentence lo_universe_s :=
  lo_universe_l (l_model_kpi_l hM) (l_model_vl_l hM)

/-- 将比较公式相对化到 J 后，所得关系与背景模型在 L 上的比较完全一致。 -/
theorem lo_rel_sat_l (hM : M.Models KPi) {n} (ρ : Env (l_model_l hM) n) (x y : Term n) :
    Formula.satisfies (image_env_l (M := l_model_l hM) (N := M) Subtype.val ρ) (l_rel_m (lo_lt_m x y)) ↔
      Lo_lt_d (M := M) (x.eval ρ).val (y.eval ρ).val :=
  (l_rel_sat_l hM (lo_lt_m x y) ρ).symm.trans
    ((lo_lt_formula_l (l_model_kpi_l hM) ρ x y).trans (lo_l_absolute_l hM (x.eval ρ) (y.eval ρ)))

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Statement
