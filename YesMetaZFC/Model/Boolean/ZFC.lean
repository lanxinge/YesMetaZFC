import YesMetaZFC.Model.Boolean.Closure
import YesMetaZFC.Model.SmallGraph.Infinity
import YesMetaZFC.Model.Boolean.Project
import YesMetaZFC.SetTheory.Axioms.ZFC
import YesMetaZFC.Model.Boolean.Choice
import YesMetaZFC.Model.ZFC.Pure.PureModel

section _merged_0_Infinity
/-! # 布尔宇宙中的无穷集合

复用单位元列表构成的原 ω 小图，所有成员边赋顶值。
有限节点的后继方程直接按列表长度核验。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B)

noncomputable def omega : BV_graph.{u, u} B where
  toWF_graph := SmallGraph.omega_graph
  val _ _ := 𝔹.top

noncomputable abbrev omega_piece (a : List PUnit.{u+1}) := (omega 𝔹).at_node (some a)

theorem omega_piece_mem (a : List PUnit.{u+1}) (G : BV_graph.{u, u} B) :
    bv_mem 𝔹 G (omega_piece 𝔹 a) =
      𝔹.iSup (fun b : {b : List PUnit.{u+1} // b.length < a.length} => bv_eq 𝔹 G (omega_piece 𝔹 b.1)) := by
  apply 𝔹.le_antisymm
  · apply (𝔹.iSup_le_iff _ _).mpr
    rintro ⟨b, hb⟩
    cases b with
    | none => exact False.elim hb
    | some b =>
        exact 𝔹.le_trans (𝔹.meet_le_right _ _)
          (𝔹.le_iSup (fun b : {b : List PUnit.{u+1} // b.length < a.length} =>
            bv_eq 𝔹 G (omega_piece 𝔹 b.1)) ⟨b, hb⟩)
  · apply (𝔹.iSup_le_iff _ _).mpr
    intro b
    exact 𝔹.le_trans (𝔹.le_meet (𝔹.le_top _) (𝔹.le_refl _))
      (mem_intro 𝔹 G (omega_piece 𝔹 a) ⟨some b.1, b.2⟩)

theorem omega_piece_step (a : List PUnit.{u+1}) (G : BV_graph.{u, u} B) :
    bv_mem 𝔹 G (omega_piece 𝔹 (.unit :: a)) =
      𝔹.join (bv_mem 𝔹 G (omega_piece 𝔹 a)) (bv_eq 𝔹 G (omega_piece 𝔹 a)) := by
  let v (n : Nat) (b : {b : List PUnit.{u+1} // b.length < n}) := bv_eq 𝔹 G (omega_piece 𝔹 b.1)
  rw [omega_piece_mem]
  apply 𝔹.le_antisymm
  · apply (𝔹.iSup_le_iff _ _).mpr
    intro b
    by_cases h : b.1.length < a.length
    · apply 𝔹.le_trans _ (𝔹.le_join_left _ _)
      rw [omega_piece_mem]
      exact 𝔹.le_iSup (v a.length) ⟨b.1, h⟩
    · have he : b.1 = a := List.ext_getElem (by have := b.2; simp only [List.length_cons] at this; omega)
        (fun _ _ _ => Subsingleton.elim _ _)
      rw [he]; exact 𝔹.le_join_right _ _
  · apply (𝔹.join_le_iff _ _ _).mpr
    constructor
    · rw [omega_piece_mem, 𝔹.iSup_le_iff]
      intro b
      exact 𝔹.le_iSup (v (a.length + 1)) ⟨b.1, by have := b.2; omega⟩
    · exact 𝔹.le_iSup (v (a.length + 1)) ⟨a, by simp⟩

theorem omega_piece_root (a : List PUnit.{u+1}) : bv_mem 𝔹 (omega_piece 𝔹 a) (omega 𝔹) = 𝔹.top :=
  (𝔹.top_le_iff _).mp (mem_root 𝔹 (omega 𝔹) ⟨some a, trivial⟩)

noncomputable def successor_value (G S : BV_graph.{u, u} B) : B := 𝔹.iInf (fun H : BV_graph.{u, u} B =>
  𝔹.iff (bv_mem 𝔹 H S) (𝔹.join (bv_mem 𝔹 H G) (bv_eq 𝔹 H G)))

theorem successor_stable (S : BV_graph.{u, u} B) : Stable 𝔹 (fun G => successor_value 𝔹 G S) :=
  stable_inf 𝔹 _ (fun H => stable_iff 𝔹 (stable_const 𝔹 _)
    (stable_join 𝔹 (stable_set 𝔹 H) (stable_eq 𝔹 H)))

/-- ω 包含空集并在完整布尔语义下对后继封闭。 -/
theorem infinity :
    (∃ E : BV_graph.{u, u} B, (∀ H : BV_graph.{u, u} B, bv_mem 𝔹 H E = 𝔹.bot) ∧
      bv_mem 𝔹 E (omega 𝔹) = 𝔹.top) ∧
    𝔹.le 𝔹.top (𝔹.iInf (fun G : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 G (omega 𝔹))
      (𝔹.iSup (fun S : BV_graph.{u, u} B => 𝔹.meet (successor_value 𝔹 G S) (bv_mem 𝔹 S (omega 𝔹)))))) := by
  constructor
  · refine ⟨omega_piece 𝔹 [], fun H => ?_, omega_piece_root 𝔹 []⟩
    rw [omega_piece_mem]
    exact 𝔹.le_antisymm ((𝔹.iSup_le_iff _ _).mpr (fun b => False.elim (Nat.not_lt_zero _ b.2))) (𝔹.bot_le _)
  · apply (bounded_all 𝔹 (omega 𝔹) _ (stable_sup 𝔹 _ (fun S =>
      stable_meet 𝔹 (successor_stable 𝔹 S) (stable_const 𝔹 _))) 𝔹.top).mpr
    rintro ⟨a, ha⟩
    cases a with
    | none => exact False.elim ha
    | some a =>
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun S : BV_graph.{u, u} B =>
        𝔹.meet (successor_value 𝔹 (omega_piece 𝔹 a) S) (bv_mem 𝔹 S (omega 𝔹))) (omega_piece 𝔹 (.unit :: a)))
      rw [𝔹.top_meet, omega_piece_root]
      apply 𝔹.le_meet _ (𝔹.le_refl _)
      exact (𝔹.le_iInf_iff _ _).mpr (fun H => (𝔹.valid_iff_iff _ _).mpr (omega_piece_step 𝔹 a H))

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_0_Infinity

section _merged_1_Schemas
/-! # 原 ZFC 的带参数模式

模式正文只要求尊重布尔等号，这一性质已经对全部开放 Project 公式证明。
分离和收集保留原参数、绑定次序与原公理形状。
-/

namespace YesMetaZFC.Model.Boolean.BV_project
open SetTheory SetTheory.Definitional BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B)

attribute [local implicit_reducible] name_structure Project.FirstOrderSemantics.reduct SetTheory.signature

theorem separation_core {n} (φ : Project.UnarySchema n) (ρ : Env 𝔹 n) :
    𝔹.le 𝔹.top (value 𝔹 (Axioms.Schema.separationCore φ) ρ) := by
  simp only [Axioms.Schema.separationCore, value, value_rename, SetTheory.Env.reindex_push_unaryUnderTwo]
  change 𝔹.le 𝔹.top (𝔹.iInf (fun G : BV_graph.{u, u} B => 𝔹.iSup (fun C : BV_graph.{u, u} B =>
    𝔹.iInf (fun H : BV_graph.{u, u} B => 𝔹.iff (bv_mem 𝔹 H C)
      (𝔹.meet (bv_mem 𝔹 H G) (value 𝔹 φ.code.erase (ρ.push H)))))))
  apply (𝔹.le_iInf_iff _ _).mpr
  intro G
  let p (H : BV_graph.{u, u} B) := value 𝔹 φ.code.erase (ρ.push H)
  apply 𝔹.le_trans _ (𝔹.le_iSup (fun C : BV_graph.{u, u} B => 𝔹.iInf (fun H : BV_graph.{u, u} B =>
    𝔹.iff (bv_mem 𝔹 H C) (𝔹.meet (bv_mem 𝔹 H G) (p H)))) (sep 𝔹 G p))
  exact (𝔹.le_iInf_iff _ _).mpr (fun H => (𝔹.valid_iff_iff _ _).mpr
    (sep_mem 𝔹 G p (value_stable 𝔹 φ.code.erase ρ) H))

theorem collection_core {n} (φ : Project.BinarySchema n) (ρ : Env 𝔹 n) :
    𝔹.le 𝔹.top (value 𝔹 (Axioms.Schema.collectionCore φ) ρ) := by
  simp only [Axioms.Schema.collectionCore, Project.Formula.forallMem, Project.Formula.existsMem,
    value, value_rename, SetTheory.Env.reindex_push_binaryUnderOne, SetTheory.Env.reindex_push_binaryUnderTwo]
  let R (G H : BV_graph.{u, u} B) := value 𝔹 φ.code.erase ((ρ.push G).push H)
  change 𝔹.le 𝔹.top (𝔹.iInf (fun G : BV_graph.{u, u} B => 𝔹.imp
    (𝔹.iInf (fun H : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 H G) (𝔹.iSup (R H))))
    (𝔹.iSup (fun C : BV_graph.{u, u} B => 𝔹.iInf (fun H : BV_graph.{u, u} B =>
      𝔹.imp (bv_mem 𝔹 H G) (𝔹.iSup (fun K => 𝔹.meet (bv_mem 𝔹 K C) (R H K))))))))
  apply (𝔹.le_iInf_iff _ _).mpr
  intro G
  rw [𝔹.valid_imp_iff]
  obtain_dep ⟨C, hC⟩ := BV_graph.collection 𝔹 G R (fun H => value_stable 𝔹 φ.code.erase (ρ.push H))
  apply 𝔹.le_trans _ (𝔹.le_iSup (fun C : BV_graph.{u, u} B => 𝔹.iInf (fun H : BV_graph.{u, u} B =>
    𝔹.imp (bv_mem 𝔹 H G) (𝔹.iSup (fun K => 𝔹.meet (bv_mem 𝔹 K C) (R H K))))) C)
  apply (bounded_all 𝔹 G _ (stable_sup 𝔹 _ (fun K => stable_meet 𝔹 (stable_const 𝔹 _)
    (value_stable_left 𝔹 φ.code.erase ρ K))) _).mpr
  intro a
  apply 𝔹.le_trans _ (hC a)
  exact 𝔹.imp_use (𝔹.le_trans (𝔹.meet_le_left _ _)
    (𝔹.iInf_le (fun H : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 H G) (𝔹.iSup (R H))) (G.at_node a)))
    (𝔹.le_trans (𝔹.meet_le_right _ _) (mem_root 𝔹 G a))

end YesMetaZFC.Model.Boolean.BV_project
end _merged_1_Schemas

section _merged_2_ZFC
/-! # 任意完备布尔代数上的标准 ZFC 名称模型

各项公理与模式直接使用已构造的名称；这里核验原 Project ZFC 并传到原纯语言理论。
名称域固定在 `Type (u+1)`，无模型存在、一致性或对象选择公理前提。
-/

namespace YesMetaZFC.Model.Boolean
open SetTheory SetTheory.Definitional BV_graph BV_project
open Logic.FirstOrder.FormalSystem.ProofT.ZFC
universe u
variable {B : Type u} (𝔹 : CB_alg B)
local_alias "N" => BV_name B

attribute [local implicit_reducible] name_structure Project.FirstOrderSemantics.reduct SetTheory.signature

/-- 原 Project ZFC 的每个公理及带参数模式均取顶值。 -/
theorem project_zfc (s : Project.Sentence) (hs : SetTheory.ZFC s) (ρ : BV_project.Env 𝔹 0) :
    𝔹.le 𝔹.top (BV_project.value 𝔹 s.formula ρ) := by
  cases hs with
  | zf hs =>
    cases hs with
    | separation φ => exact closure_valid 𝔹 _ ρ (fun b => separation_core 𝔹 φ ⟨b, ρ.free⟩)
    | collection φ => exact closure_valid 𝔹 _ ρ (fun b => collection_core 𝔹 φ ⟨b, ρ.free⟩)
    | extensionality =>
      change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.iInf (fun H : N =>
        𝔹.imp (𝔹.iInf (fun K : N => 𝔹.iff (bv_mem 𝔹 K G) (bv_mem 𝔹 K H))) (bv_eq 𝔹 G H))))
      apply (𝔹.le_iInf_iff _ _).mpr
      intro G
      apply (𝔹.le_iInf_iff _ _).mpr
      intro H
      rw [𝔹.valid_imp_iff]
      apply le_eq_of_mem 𝔹 G H
      · intro K
        exact (𝔹.le_imp_iff _ _ _).mp (((𝔹.le_meet_iff _ _ _).mp
          (𝔹.iInf_le (fun K : N => 𝔹.iff (bv_mem 𝔹 K G) (bv_mem 𝔹 K H)) K)).1)
      · intro K
        exact (𝔹.le_imp_iff _ _ _).mp (((𝔹.le_meet_iff _ _ _).mp
          (𝔹.iInf_le (fun K : N => 𝔹.iff (bv_mem 𝔹 K G) (bv_mem 𝔹 K H)) K)).2)
    | emptySet =>
      change 𝔹.le 𝔹.top (𝔹.iSup (fun G : N => 𝔹.iInf (fun H : N => 𝔹.neg (bv_mem 𝔹 H G))))
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun G : N => 𝔹.iInf (fun H : N => 𝔹.neg (bv_mem 𝔹 H G)))
        (BV_graph.empty 𝔹.toPO_bot))
      apply (𝔹.le_iInf_iff _ _).mpr
      intro H; rw [empty_mem]; exact 𝔹.le_refl _
    | pairing =>
      change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.iInf (fun H : N => 𝔹.iSup (fun C : N =>
        𝔹.iInf (fun K : N => 𝔹.iff (bv_mem 𝔹 K C) (𝔹.join (bv_eq 𝔹 K G) (bv_eq 𝔹 K H)))))))
      apply (𝔹.le_iInf_iff _ _).mpr
      intro G
      apply (𝔹.le_iInf_iff _ _).mpr
      intro H
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun C : N => 𝔹.iInf (fun K : N =>
        𝔹.iff (bv_mem 𝔹 K C) (𝔹.join (bv_eq 𝔹 K G) (bv_eq 𝔹 K H)))) (pair 𝔹 G H))
      exact (𝔹.le_iInf_iff _ _).mpr (fun K => (𝔹.valid_iff_iff _ _).mpr (pair_mem 𝔹 G H K))
    | union =>
      change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.iSup (fun C : N => 𝔹.iInf (fun K : N =>
        𝔹.iff (bv_mem 𝔹 K C) (𝔹.iSup (fun H : N => 𝔹.meet (bv_mem 𝔹 H G) (bv_mem 𝔹 K H)))))))
      apply (𝔹.le_iInf_iff _ _).mpr
      intro G
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun C : N => 𝔹.iInf (fun K : N =>
        𝔹.iff (bv_mem 𝔹 K C) (𝔹.iSup (fun H : N => 𝔹.meet (bv_mem 𝔹 H G) (bv_mem 𝔹 K H))))) (union 𝔹 G))
      exact (𝔹.le_iInf_iff _ _).mpr (fun K => (𝔹.valid_iff_iff _ _).mpr (union_mem 𝔹 G K))
    | powerSet =>
      change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.iSup (fun C : N =>
        𝔹.iInf (fun H : N => 𝔹.iff (bv_mem 𝔹 H C) (subset 𝔹 H G)))))
      apply (𝔹.le_iInf_iff _ _).mpr
      intro G
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun C : N =>
        𝔹.iInf (fun H : N => 𝔹.iff (bv_mem 𝔹 H C) (subset 𝔹 H G))) (power 𝔹 G))
      exact (𝔹.le_iInf_iff _ _).mpr (fun H => (𝔹.valid_iff_iff _ _).mpr (power_mem 𝔹 G H))
    | foundation =>
      change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.imp (nonempty_value 𝔹 G)
        (𝔹.iSup (fun H : N => 𝔹.meet (bv_mem 𝔹 H G) (minimal 𝔹 G H)))))
      exact (𝔹.le_iInf_iff _ _).mpr (fun G => (𝔹.valid_imp_iff _ _).mpr (BV_graph.foundation 𝔹 G))
    | infinity =>
      let P (O : N) := 𝔹.meet
        (𝔹.iSup (fun E : N => 𝔹.meet (𝔹.iInf (fun H : N => 𝔹.neg (bv_mem 𝔹 H E))) (bv_mem 𝔹 E O)))
        (𝔹.iInf (fun G : N => 𝔹.imp (bv_mem 𝔹 G O)
          (𝔹.iSup (fun S : N => 𝔹.meet (successor_value 𝔹 G S) (bv_mem 𝔹 S O)))))
      change 𝔹.le 𝔹.top (𝔹.iSup P)
      apply 𝔹.le_trans _ (𝔹.le_iSup P (BV_graph.omega 𝔹))
      obtain_dep ⟨⟨E, he, ho⟩, hs⟩ := BV_graph.infinity 𝔹
      apply 𝔹.le_meet _ hs
      apply 𝔹.le_trans _ (𝔹.le_iSup (fun E : N => 𝔹.meet
        (𝔹.iInf (fun H : N => 𝔹.neg (bv_mem 𝔹 H E))) (bv_mem 𝔹 E (BV_graph.omega 𝔹))) E)
      rw [ho]
      apply 𝔹.le_meet _ (𝔹.le_refl _)
      apply (𝔹.le_iInf_iff _ _).mpr
      intro H; rw [he H]; exact 𝔹.le_refl _
  | choice =>
    change 𝔹.le 𝔹.top (𝔹.iInf (fun G : N => 𝔹.imp
      (𝔹.meet (𝔹.iInf (fun H : N => 𝔹.imp (bv_mem 𝔹 H G) (nonempty_value 𝔹 H))) (pairwise_disjoint 𝔹 G))
      (𝔹.iSup (fun C : N => 𝔹.iInf (fun H : N => 𝔹.imp (bv_mem 𝔹 H G) (selects 𝔹 C H))))))
    apply (𝔹.le_iInf_iff _ _).mpr
    intro G
    rw [𝔹.valid_imp_iff]
    obtain_dep ⟨C, hc⟩ := BV_graph.choice 𝔹 G _ (𝔹.meet_le_left _ _) (𝔹.meet_le_right _ _)
    exact 𝔹.le_trans hc (𝔹.le_iSup (fun C : N =>
      𝔹.iInf (fun H : N => 𝔹.imp (bv_mem 𝔹 H G) (selects 𝔹 C H))) C)

/-- 任意完备布尔代数的全部小名称实际满足原纯语言 ZFC 理论。 -/
theorem bv_models_zfc : (name_model 𝔹).models PureModel.theory := by
  intro φ ⟨s, hs, he⟩ ρ
  subst φ
  change 𝔹.le 𝔹.top (BV_str.value 𝔹 (name_structure 𝔹) (Project.fo_formula s.formula s.freeClosed) ρ)
  rw [BV_project.formula_correct 𝔹 s.formula s.freeClosed ρ (fun _ => BV_graph.empty 𝔹.toPO_bot)]
  exact project_zfc 𝔹 s hs _

/-- 在实际命题布尔代数中实例化，直接由原 Hilbert 可靠性给出裸 ZFC 一致性。 -/
theorem zfc_consistent : Logic.FirstOrder.Derives.Consistent PureModel.theory
    ([] : Logic.FirstOrder.Context ℒ []) :=
  (name_rules prop_algebra).consistent_of_models
    (fun h => h Logic.FirstOrder.Env.empty (fun h => h)) (bv_models_zfc prop_algebra)

end YesMetaZFC.Model.Boolean
end _merged_2_ZFC
