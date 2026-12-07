import YesMetaZFC.Model.Forcing.Iteration.Stage.Basic
import YesMetaZFC.Model.Forcing.Applications.Cohen.Names
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 添加量名称参数化的坐标后继实例

Cohen 条件集、序关系和顶名称由既有全局构造取得，再装入部分函数后继。
添加量可以依赖先前泛型，第二坐标继续使用前阶段的内部名称力迫。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 添加量名称确定整个 Cohen 后继，规范名称和偏序集合均由实际构造式给出。 -/
set_predicate Row_cohen_d / row_cohen_m (α B R e κ D V) in M using I :=
  ⟪∃ A T t, cohen_names_sat_l(B, R, B, κ, A, T, t) ∧ row_next_sat_l(α, B, R, e, A, T, t, D, V)⟫


/-- 唯一性同时消去名称见证差异与具体二步条件表示差异。 -/
theorem row_cohen_unique_l (hZF : M.Models ZF) {α B R e κ D V D' V'}
    (O : Cond_order_d M B R B) (hκ : Name_d M B κ)
    (h : Row_cohen_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R e κ D V)
    (h' : Row_cohen_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R e κ D' V') :
    D = D' ∧ V = V' := by
  obtain_dep ⟨A, T, t, hN, hD⟩ := h
  obtain_dep ⟨A', T', t', hN', hD'⟩ := h'
  obtain_dep ⟨ha, hr, ht⟩ := cohen_names_unique_l O hZF hκ hN hN'
  subst A'
  subst T'
  subst t'
  exact row_next_unique_l M hZF.1 hD hD'

/-- 任意已有坐标阶段都可实际添加指定名称数量的 Cohen 实数后继，保留两类支撑。 -/
theorem row_cohen_successor_l (hZF : M.Models ZF)
    {α β B R e κ : M.Domain} (h : Row_stage_d M α B R e) (hβ : M.SuccessorOf β α)
    (hκ : Name_d M B κ) : ∃ D V G, Row_stage_d M β D V e ∧
        Row_cohen_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R e κ D V ∧
        Reg_embed_d M B R B D V D G ∧
        (∀ p q, Entry_d M p q G ↔ M.mem p B ∧ q = p) ∧
        Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R D V ∧
        ∀ {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) k ω, M.IsOmega ω →
          (∀ p, M.mem p B → Row_supp_d I k ω p) → ∀ q, M.mem q D → Row_supp_d I k ω q := by
  have nz {p} (hp : M.mem p B) : p ≠ B := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hp)
  obtain_dep ⟨A, T, t, hNames, _⟩ := cohen_names_l h.order hZF hκ
  obtain_dep ⟨D, V, G, hStage, hNext, hReg, hId, hRestr, hSupp⟩ :=
    row_successor_l hZF h hβ hNames.1.1 hNames.1.2.1 hNames.1.2.2
      (hNames.2.2.2.1 e h.base (nz h.base)) (hNames.2.2.2.2 e h.base (nz h.base))
  exact_pack ⟨D, V, G, hStage, ⟨A, T, t, hNames, hNext⟩, hReg, hId, hRestr, hSupp⟩

end YesMetaZFC.Model.Forcing.Internal
