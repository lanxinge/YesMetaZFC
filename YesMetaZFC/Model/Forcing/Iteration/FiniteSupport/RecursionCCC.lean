import YesMetaZFC.Model.Forcing.TwoStep.CCC.Preservation
import YesMetaZFC.Model.Forcing.Stage.CCC
import YesMetaZFC.Model.Forcing.Iteration.Stage.Basic
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.CCC
import YesMetaZFC.Model.Forcing.Iteration.Recursion.Basic

section _merged_0_SuccessorCCC
/-! # 名称后继的坐标实现保存 CCC -/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

theorem row_next_ccc_l (hZFC : M.Models ZFC) {ω α β B R e A T t D V}
    (hω : M.IsOmega ω) (hs : Row_stage_d M α B R e) (hβ : M.SuccessorOf β α)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B)
    (hT : Name_d M B T)
    (hP : Forces_d M B R B (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) e)
    (hC : Forces_d M B R B (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A T) e)
    (h : Row_next_d M α B R e A T t D V) :
    Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D V D := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨W, C, S, _, hStep, hRep⟩ := h
  have L := two_step_order_l hs.order hZF hStep hT hP
  obtain_dep ⟨D', V', F, hD', hF, hBij, hGraph, hV', _, hReg, _⟩ := two_step_rows_l hZF hStep L hβ hs.rows
  have hRep' : Row_repr_d M α t C S D' V' := ⟨hD', hGraph, fun p q => (hV' p q).trans
    ⟨fun ⟨c, d, hc, hd, hcd⟩ => ⟨c, d, ((hF c p).mp hc).1, ((hF d q).mp hd).1,
      ((hF c p).mp hc).2, ((hF d q).mp hd).2, hcd⟩,
      fun ⟨c, d, hc, hd, hcp, hdq, hcd⟩ => ⟨c, d, (hF c p).mpr ⟨hc, hcp⟩, (hF d q).mpr ⟨hd, hdq⟩, hcd⟩⟩⟩
  obtain_dep ⟨heD, heV⟩ := row_repr_unique_l M hZF.1 hRep' hRep
  subst D'
  subst V'
  exact reg_surj_ccc_l hZF (two_step_ccc_l hs.order hZFC hω hc hStep hT hP hC) hReg
    (fun q hq _ => (hBij.2 q hq).elim fun p hp => ⟨p, hp.2⟩)

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_SuccessorCCC

section _merged_1_SystemCCC
/-! # 模型内有限支撑迭代的 CCC 定理

后继证书指明真实名称偏序、被迫 CCC 及实际二步重编码。零阶段由空函数刻画，
非零极限由有限尾支撑计数处理；最后对原 CCC 公式作内部超限归纳。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

/-- 后继规格保存实际被迫 CCC 的名称及其坐标装配。 -/
noncomputable def Row_ccc_next_d (α B R e D V : M.Domain) : Prop := ∃ A T t,
  Name_d M B T ∧
  Forces_d M B R B (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) e ∧
  Forces_d M B R B (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A T) e ∧
  Row_next_d M α B R e A T t D V

/-- 每个名称后继被迫 CCC 的有限支撑系统，其所有内部阶段都满足 CCC。 -/
theorem row_system_ccc_l (hZFC : M.Models ZFC) {γ F H e ω}
    (h : Row_system_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) γ F H e)
    (hω : M.IsOmega ω)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω F)
    (hNext : ∀ α β D V, M.SuccessorOf β α → Entry_d M β D F → Entry_d M β V H →
      ∃ B R, Entry_d M α B F ∧ Entry_d M α R H ∧ Row_ccc_next_d α B R e D V) :
    ∀ δ D V, Entry_d M δ D F → Entry_d M δ V H → Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D V D := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 3 := ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push H).push ω
  let φ : UnarySchema 3 := {
    code := closedₛ .forallE (.forallE (.imp (entry_m (.bound 2) (.bound 1) (.bound 5))
      (.imp (entry_m (.bound 2) .newest (.bound 4)) (ccc_m kpair_convention_l (.bound 3) (.bound 1) .newest (.bound 1))))) }
  have hφ δ : φ.denote ρ δ ↔ ∀ D V, Entry_d M δ D F → Entry_d M δ V H → Ccc_d M I ω D V D := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      entry_sat_l M hZF.1, ccc_sat_l I hZF.1]
    rfl
  intro δ D V hD hV
  apply (hφ δ).mp ?_ D V hD hV
  apply (h.conditions.1.mem ((h.conditions.2.2 δ).mpr ⟨D, hD⟩)).induction (fun β => φ.denote ρ β)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ.neg ρ δ
    exact ⟨C, fun β => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC β⟩
  · intro β hβ ih
    apply (hφ β).mpr
    intro D V hD hV
    rcases Structure.IsOrdinal.classify hZF.1 hβ with hz | hs | hl
    · intro A ha
      obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
      have he := hZF.1.eq_of_same_members o e (fun i => iff_of_false (ho i) (h.empty i))
      have heω : M.mem e ω := he ▸ hoω
      apply ZF.exists_inclusionInjection hZF I
      intro p hp
      have hr := (h.stages β D V hD hV).rows p (ha.1 p hp).1
      have he := row_ext_l hZF.1 hr (row_empty_l M (α := β) h.empty) (fun i s =>
        ⟨fun his => False.elim (hz i (hr.domain i s his)),
          fun ⟨v, _, hv⟩ => False.elim (h.empty v hv)⟩)
      exact he ▸ heω
    · obtain_dep ⟨α, _, hs⟩ := hs
      obtain_dep ⟨B, R, hB, hR, A, T, t, hT, hP, hC, hn⟩ := hNext α β D V hs hD hV
      exact row_next_ccc_l hZFC hω (h.stages α B R hB hR) hs
        ((hφ α).mp (ih α hs.predecessor_mem) B R hB hR) hT hP hC hn
    · exact row_stage_ccc_l hZFC h hω hl hS hD hV
        (fun α B R hα hB hR => (hφ α).mp (ih α hα) B R hB hR)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_SystemCCC

section _merged_2_RecursionCCC
/-! # 原公式后继规则的有限支撑 CCC 装配

规则须返回实际名称及二步编码。一般后继保持已在 `two_step_ccc_l` 证明；这里
仅将已构造递归的精确前缀方程接到模型内 CCC 超限归纳。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

noncomputable def Row_ccc_rule_d (I : kpair_convention_l.Interpretation M) {n}
    (φ : BinarySchema (n+4)) (ρ : Env M n) : Prop :=
  ∀ δ F H e D V, Row_system_d I δ F H e → (∃ α, M.SuccessorOf δ α) →
    φ.denote (row_rule_env_l ρ δ F H e) D V →
    ∃ α B R, M.SuccessorOf δ α ∧ Entry_d M α B F ∧ Entry_d M α R H ∧ Row_ccc_next_d α B R e D V

theorem row_iteration_ccc_l (hZFC : M.Models ZFC) {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {γ ω e F H}
    (hω : M.IsOmega ω)
    (hRule : Row_rule_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω φ ρ)
    (hC : Row_ccc_rule_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) φ ρ)
    (h : Row_iteration_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω e φ ρ γ F H) :
    ∀ δ D V, Entry_d M δ D F → Entry_d M δ V H → Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D V D := by
  let hZF := ZFC.models_zf_l hZFC
  apply row_system_ccc_l hZFC h.1 hω h.2.1
  intro α β D V hβ hD hV
  obtain_dep ⟨A, C, hA, hH, hi, ha⟩ := row_iteration_step_l hZF hω hRule h hD hV
  have hα := hi.1.conditions.1.mem hβ.predecessor_mem
  rcases ha with ⟨hs, ha⟩ | hl
  · rw [row_rule_env_cons_l ρ β A C e] at ha
    obtain_dep ⟨α', B, R, hβ', hB, hR, hn⟩ := hC β A C e D V hi.1 hs ha
    have he := Structure.SuccessorOf.predecessor_eq hZF.1 hα hβ hβ'
    subst α'
    exact ⟨B, R, ((hA.2 α B).mp hB).2, ((hH.2 α R).mp hR).2, hn⟩
  · exact False.elim (successor_not_union_l hα hβ hl.sup)

/-- 给定已实现的原公式 CCC 后继规则，一次构造整个有限支撑迭代及全部阶段 CCC。 -/
theorem row_iteration_ccc_exists_l (hZFC : M.Models ZFC) {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {γ ω e}
    (hω : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e) (hγ : M.IsOrdinal γ)
    (hRule : Row_rule_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω φ ρ)
    (hC : Row_ccc_rule_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) φ ρ) : ∃ F H,
    Row_iteration_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω e φ ρ γ F H ∧
    ∀ δ D V, Entry_d M δ D F → Entry_d M δ V H → Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D V D := by
  obtain_dep ⟨F, H, h⟩ := row_iteration_l (ZFC.models_zf_l hZFC) hω he hRule hγ
  exact ⟨F, H, h, row_iteration_ccc_l hZFC hω hRule hC h⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_RecursionCCC
