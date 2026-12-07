import YesMetaZFC.Model.Forcing.Iteration.Recursion.Syntax

section _merged_0_InvariantSyntax
/-! # 递归轨迹合法性的实际归纳公式 -/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

noncomputable def row_invariant_s {n} (φ : BinarySchema (n+4)) (k : Bool) : UnarySchema (n+2) := {
  code := closedₛ[by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨Formula.isRecursiveSequence_freeClosed _ _ _ _ _ (Definitional.TermVector.boundParameters_freeClosed _ _) rfl rfl,
      row_good_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩] .forallE (.imp (Formula.isRecursiveSequence kpair_convention_l (row_op_s φ k)
    (Definitional.TermVector.boundParameters (n+2) 2) .newest (.bound 1))
    (.existsE (.existsE (row_good_m k (.bound 5) (.bound 4) (.bound 2) (.bound 3) (.bound 1) .newest)))) }

theorem row_invariant_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n}
    (φ : BinarySchema (n+4)) (ρ : Env M n) (k : Bool) (ω e α) :
    (row_invariant_s φ k).denote (row_op_env_l ρ ω e) α ↔
      ∀ S, M.IsRecursiveSequence I (Row_op_d I k ω e φ ρ) S α → ∃ F H, Row_good_d I k ω e S α F H := by
  have ho : (row_op_s φ k).denote (row_op_env_l ρ ω e) = Row_op_d I k ω e φ ρ :=
    funext fun S => funext fun c => propext (row_op_denote_l I hE φ ρ k ω e S c)
  simp only [row_invariant_s, schema_eval, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isRecursiveSequence_iff I hE,
    Definitional.TermVector.evalEnv_boundParameters_two, Formula.satisfies_exists_iff,
    row_good_sat_l I hE, ho]
  rfl

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_InvariantSyntax

section _merged_1_Step
/-! # 递归算子的全定义性与合法一步保持

后继与自身并两分支互斥；零属于后一分支。合法历史的长度及两张投影图都
唯一，因此原公式算子确为函数式，且其真实输出延长全部早期阶段链接。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
include hZF

omit hZF in
theorem successor_not_union_l {δ α} (hα : M.IsOrdinal α) (hδ : M.SuccessorOf δ α)
    (h : M.IsUnionOf δ δ) : False := by
  obtain_dep ⟨β, hβ, hαβ⟩ := (h α).mp hδ.predecessor_mem
  rcases (hδ β).mp hβ with hβα | hβα
  · have hh := hα.transitive β hβα α hαβ
    exact hα.wellOrder.linear.irrefl α hh hh
  · have hh := (hβα α).mp hαβ
    exact hα.wellOrder.linear.irrefl α hh hh

theorem row_action_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {k ω δ F H e}
    (hω : M.IsOmega ω) (hRule : Row_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω φ ρ)
    (h : Row_system_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ F H e) (hSupp : Row_system_supp_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω F) :
    ∃ D V, Row_action_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) φ k ρ ω δ F H e D V ∧ Row_extend_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω δ F H e D V ∧
      ∀ D' V', Row_action_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) φ k ρ ω δ F H e D' V' → D' = D ∧ V' = V := by
  classical
  by_cases hs : ∃ α, M.SuccessorOf δ α
  · obtain_dep ⟨D, V, hd, he, hu⟩ := hRule δ F H e h hSupp hs
    rw [← row_rule_env_cons_l ρ δ F H e] at hd hu
    refine ⟨D, V, Or.inl ⟨hs, hd⟩, he, fun D' V' h' => ?_⟩
    rcases h' with h' | h'
    · exact hu D' V' h'.2
    · exact False.elim (hs.elim fun _ hα => successor_not_union_l (h.conditions.1.mem hα.predecessor_mem) hα h'.sup)
  · have hδ : M.IsUnionOf δ δ := by
      rcases Structure.IsOrdinal.classify hZF.1 h.conditions.1 with hz | hs' | hl
      · exact fun x => ⟨fun hx => False.elim (hz x hx), fun ⟨y, hy, _⟩ => False.elim (hz y hy)⟩
      · obtain_dep ⟨α, _, hα⟩ := hs'
        exact False.elim (hs ⟨α, hα⟩)
      · exact fun x => ⟨fun hx => hl.2.2 x hx, fun ⟨y, hy, hx⟩ => h.conditions.1.transitive y hy x hx⟩
    obtain_dep ⟨σ, D, V, hSpec, hStage, hLinks⟩ := row_limit_l hZF h hω k hSupp
    have he := hSpec.sup.eq hZF.1 hδ
    subst σ
    refine ⟨D, V, Or.inr hSpec, ⟨hStage, fun α B R hB hR => (hLinks α B R hB hR).1,
      fun p hp => ((hSpec.conditions p).mp hp).2.1⟩, fun D' V' h' => ?_⟩
    rcases h' with h' | h'
    · exact False.elim (hs h'.1)
    · exact (row_limit_unique_l (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) hZF.1 h' hSpec).2

omit hZF in
theorem row_op_decode_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {k ω e S c δ F H}
    (h : Row_good_d (kpair_interpretation_l M hE hP) k ω e S δ F H) (hc : Row_op_d (kpair_interpretation_l M hE hP) k ω e φ ρ S c) :
    ∃ D V, Row_action_d (kpair_interpretation_l M hE hP) φ k ρ ω δ F H e D V ∧ KPair_d M c D V := by
  rcases hc with ⟨δ', F', H', D, V, h', ha, hc⟩ | ⟨hn, _⟩
  · have hd := Structure.IsSequenceOfLength.length_eq hE h.1 h'.1
    obtain_dep ⟨hf, hh⟩ := row_history_unique_l hE h.2.1 h'.2.1
    subst δ'; subst F'; subst H'
    exact ⟨D, V, ha, hc⟩
  · exact False.elim (hn ⟨δ, F, H, h⟩)

/-- 对任意集合输入全定义；合法历史给出真正迭代阶段，无效历史只返回空集。 -/
theorem row_op_total_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {k ω e}
    (hω : M.IsOmega ω) (hRule : Row_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω φ ρ) (S : M.Domain) :
    ∃ c, Row_op_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e φ ρ S c ∧ ∀ c', Row_op_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e φ ρ S c' → c' = c := by
  classical
  by_cases hg : ∃ δ F H, Row_good_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e S δ F H
  · obtain_dep ⟨δ, F, H, hg⟩ := hg
    obtain_dep ⟨D, V, ha, _, hu⟩ := row_action_l hZF hω hRule hg.2.2.1 hg.2.2.2
    obtain_dep ⟨c, hc⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total D V
    refine ⟨c, Or.inl ⟨δ, F, H, D, V, hg, ha, hc⟩, fun c' h' => ?_⟩
    obtain_dep ⟨D', V', ha', hc'⟩ := row_op_decode_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hg h'
    obtain_dep ⟨hd, hv⟩ := hu D' V' ha'
    subst D'; subst V'
    exact kpair_unique_l M hZF.1 hc' hc
  · obtain_dep ⟨c, hc⟩ := KP.exists_empty (ZF.modelsKP hZF)
    refine ⟨c, Or.inr ⟨hg, hc⟩, fun c' h' => ?_⟩
    rcases h' with ⟨δ, F, H, _, _, hh, _⟩ | ⟨_, hc'⟩
    · exact False.elim (hg ⟨δ, F, H, hh⟩)
    · exact hZF.1.eq_of_same_members c' c (fun x => ⟨fun h => False.elim (hc' x h), fun h => False.elim (hc x h)⟩)

/-- 真实递归轨迹上的一步同时返回实际偏序对与全部阶段保持性质。 -/
theorem row_op_extend_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {k ω e S c δ F H}
    (hω : M.IsOmega ω) (hRule : Row_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω φ ρ)
    (h : Row_good_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e S δ F H) (hc : Row_op_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e φ ρ S c) :
    ∃ D V, KPair_d M c D V ∧ Row_action_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) φ k ρ ω δ F H e D V ∧ Row_extend_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω δ F H e D V := by
  obtain_dep ⟨D, V, ha, he, hu⟩ := row_action_l hZF hω hRule h.2.2.1 h.2.2.2
  obtain_dep ⟨D', V', ha', hc'⟩ := row_op_decode_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) h hc
  obtain_dep ⟨hd, hv⟩ := hu D' V' ha'
  subst D'; subst V'
  exact ⟨D, V, hc', ha, he⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Step

section _merged_2_Invariant
/-! # 任意内部长度递归轨迹的阶段系统不变式

对实际公式“每张该长度递归图均为合法历史”作内部序数归纳。所有旧阶段来自
更短的递归前缀，投影与限制交换保证新链接连接的是原来的同一阶段。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

theorem row_recursive_good_l (hZF : M.Models ZF) {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {k ω e α S}
    (hω : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e)
    (hRule : Row_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω φ ρ)
    (hRec : M.IsRecursiveSequence (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      (Row_op_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e φ ρ) S α) :
    ∃ F H, Row_good_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) k ω e S α F H := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ψ := row_invariant_s φ k
  let η := row_op_env_l ρ ω e
  apply (row_invariant_sat_l I hZF.1 φ ρ k ω e α).mp ?_ S hRec
  apply hRec.1.1.induction (fun β => ψ.denote η β)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ.neg η α
    refine ⟨C, fun β => ?_⟩
    simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC β
  · intro β hβ ih
    apply (row_invariant_sat_l I hZF.1 φ ρ k ω e β).mpr
    intro T hT
    -- 每个实际输出来自较短的合法历史，故确为一个新的偏序对。
    have step i c (hic : Entry_d M i c T) :
        ∃ Q F H D V, M.IsRestrictionOf I Q T i ∧ Row_good_d I k ω e Q i F H ∧
          KPair_d M c D V ∧ Row_extend_d I k ω i F H e D V := by
      have hi := (hT.1.2.2 i).mpr ⟨c, hic⟩
      obtain_dep ⟨Q, hQ, hc⟩ := hT.2 i hi c hic
      obtain_dep ⟨F, H, hg⟩ := (row_invariant_sat_l I hZF.1 φ ρ k ω e i).mp (ih i hi) Q (hT.restriction hi hQ)
      obtain_dep ⟨D, V, hdv, _, hExt⟩ := row_op_extend_l hZF hω hRule hg hc
      exact_pack ⟨Q, F, H, D, V, hQ, hg, hdv, hExt⟩
    have hpairs i c (hic : Entry_d M i c T) : ∃ D V, KPair_d M c D V := by
      obtain_dep ⟨_, _, _, D, V, _, _, hc, _⟩ := step i c hic
      exact ⟨D, V, hc⟩
    obtain_dep ⟨F, H, hh, hF, hH⟩ := row_history_exists_l hZF hT.1 hpairs
    -- 双投影在每个前缀上与归纳所得系统相同，故可直接转移前缀链接。
    have stage i B R (hB : Entry_d M i B F) (hR : Entry_d M i R H) :
        Row_stage_d M i B R e ∧ (∀ p, M.mem p B → Row_supp_d I k ω p) ∧
        ∀ j P V, M.mem j i → Entry_d M j P F → Entry_d M j V H → Row_link_d I j P V B R := by
      obtain_dep ⟨c, hic, hbr⟩ := (row_history_entry_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hT.1 hh i B R).mp ⟨hB, hR⟩
      obtain_dep ⟨Q, A, C, D, V, hQ, hg, hdv, hExt⟩ := step i c hic
      obtain_dep ⟨hb, hr⟩ := kpair_injective_l M hbr hdv
      subst D; subst V
      have hA := row_part_restrict_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hQ hh.1 hg.2.1.1
      have hC := row_part_restrict_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hQ hh.2 hg.2.1.2
      exact ⟨hExt.1, hExt.2.2, fun j P V hji hp hv =>
        hExt.2.1 j P V ((hA.2 j P).mpr ⟨hji, hp⟩) ((hC.2 j V).mpr ⟨hji, hv⟩)⟩
    refine_pack ⟨F, H, hT.1, hh, ⟨hF, hH, he, fun i B R hB hR => (stage i B R hB hR).1, ?_⟩, ?_⟩
    · intro i j B R D V hB hR hD hV hij
      have hi := (hF.2.2 i).mpr ⟨B, hB⟩
      have hj := (hF.2.2 j).mpr ⟨D, hD⟩
      rcases hβ.wellOrder.linear.compare i hi j hj with hEq | hij' | hji
      · have heq := hZF.1.eq_of_same_members i j hEq
        subst j
        have hb := hF.2.1.2 i B D hB hD
        have hv := hH.2.1.2 i R V hR hV
        subst D; subst V
        exact row_link_id_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) (stage i B R hB hR).1.order (stage i B R hB hR).1.rows
      · exact (stage j D V hD hV).2.2 i B R hij' hB hR
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) j (hij j hji))
    · intro i B hB p hp
      obtain_dep ⟨R, hR⟩ := (hH.2.2 i).mp ((hF.2.2 i).mpr ⟨B, hB⟩)
      exact (stage i B R hB hR).2.1 p hp

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Invariant
