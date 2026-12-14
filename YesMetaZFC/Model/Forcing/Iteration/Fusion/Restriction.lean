import YesMetaZFC.Model.Forcing.Iteration.Fusion.Basic

/-! # 实际可数支撑条件的共尾前缀表示

由现有极限条件自动生成模型内的相容前缀图。随后融合严格恢复原条件，给出
融合接口的通用实际实例；输入可以来自任意已构造的可数支撑迭代。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

theoremₛ row_fusion_restrict_l (hZF : M.Models ZF) {δ F H e ω D V J q}
    (h : Row_system_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ F H e)
    (hl : Row_limit_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) true ω δ F H δ D V)
    (hq : M.mem q D) (hJ : M.MemberSubset J δ)
    (hcof : ∀ i, M.mem i δ → ∃ α, M.mem α J ∧ M.mem i α) : ∃ Q,
    Row_fusion_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ F J Q ∧
    ∀ α p, Entry_d M α p Q ↔ M.mem α J ∧
      M.IsRestrictionOf (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p q α := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtainₛ X, hX, Q, hQ, edge := ⟪α ∈ J ↦ p | Formula.satisfies_isRestriction_iff(p, q, α)⟫ using I
  case total =>
    intro α _
    obtainₛ p, hp := ⟪q ↾ α⟫ using I
    exact ⟨p, hp⟩
  case unique => exact fun α _ p r hp hr => hp.eq hZF.1 hr
  refine ⟨Q, ⟨hQ.1, hQ.2.1, hJ, hcof, ?_, ?_⟩, edge⟩
  · intro α p hp
    obtain ⟨hα, hpq⟩ := (edge α p).mp hp
    obtain ⟨B, hB⟩ := (h.conditions.2.2 α).mp (hJ α hα)
    exact ⟨B, hB, row_lim_prefix_l I hZF.1 ((hl.conditions q).mp hq) hB hpq⟩
  · intro α β p r hp hr hαβ
    exact ((edge β r).mp hr).2.trans ((edge α p).mp hp).2 hαβ

/-- 共尾前缀图的实际并恢复原条件，同时给出任一早期前缀上的加强关系。 -/
theoremₛ row_fusion_reconstruct_l (hZF) ..
    (h)
    (hω : M.IsOmega ω)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) true ω F)
    (hl hq hJ hcof) : ∃ Q,
    Row_fusion_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ F J Q ∧
    (∀ v, M.mem v q ↔ ∃ α p, Entry_d M α p Q ∧ M.mem v p) ∧
    ∀ α p, Entry_d M α p Q → M.IsRestrictionOf
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p q α ∧ Entry_d M q p V := by
  obtain_dep ⟨Q, hQ, he⟩ := row_fusion_restrict_l hZF h hl hq hJ hcof
  have qr := ((hl.conditions q).mp hq).1
  refine ⟨Q, hQ, fun v => ⟨fun hv => ?_, ?_⟩, fun α p hp => ?_⟩
  · obtain_dep ⟨i, s, his⟩ := qr.graph v hv
    obtain_dep ⟨α, hα, hiα⟩ := hcof i (qr.domain i s ⟨v, his, hv⟩)
    obtain ⟨p, hp⟩ := (hQ.domain α).mp hα
    obtain_dep ⟨w, hw, hwp⟩ := (((he α p).mp hp).2.2 i s).mpr ⟨hiα, v, his, hv⟩
    exact ⟨α, p, hp, kpair_unique_l M hZF.1 hw his ▸ hwp⟩
  · rintro ⟨α, p, hp, hv⟩
    have hr := ((he α p).mp hp).2
    obtain_dep ⟨i, s, his⟩ := hr.1 v hv
    obtain_dep ⟨w, hw, hwq⟩ := ((hr.2 i s).mp ⟨v, his, hv⟩).2
    exact kpair_unique_l M hZF.1 hw his ▸ hwq
  · obtain_dep ⟨B, hB, _⟩ := hQ.conditions α p hp
    obtain ⟨R, hR⟩ := (h.relations.2.2 α).mp ((h.conditions.2.2 α).mpr ⟨B, hB⟩)
    have hpre := ((he α p).mp hp).2
    exact ⟨hpre, (row_lim_link_l hZF h hω hl hB hR (hS α B hB)).below q p hq hpre⟩

end YesMetaZFC.Model.Forcing.Internal
