import YesMetaZFC.Model.Forcing.Iteration.Proper.Thread.Limit
import YesMetaZFC.Model.Forcing.Iteration.Proper.Thread.Master
import YesMetaZFC.Model.Forcing.Iteration.Recursion.Basic
import YesMetaZFC.Model.Forcing.Iteration.Proper.Model.Rule

section _merged_0_Limit
/-! # 任意内部极限的完整 proper 区间步骤

在 γ=sup(N∩β) 处读取原迭代的真实支撑极限，融合实际递归序列，再利用 N 中
旧条件的支撑界恢复 β 阶段的主性与完整尾部加强。较短区间由内部归纳假设供给。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_limit_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b β χ H N}
    (hRule : Row_rule_d I true ω φ ρ) (h : Row_iteration_d I true ω b φ ρ δ F G)
    (hN : Hsub_d I ω χ H N) (hFN : M.mem F N) (hGN : M.mem G N) (hωN : M.mem ω N)
    (hβ : M.IsLimitOrdinal β) (hβN : M.mem β N)
    (hPast : ∀ ξ, M.mem ξ N → M.mem ξ β → Row_pil_stage_d I F G b N ξ) :
    Row_pil_stage_d I F G b N β := by
  classical
  have hω := hN.1
  intro α B R D V hαN hαβ hB hR hD hV
  have hαδ := (h.1.conditions.2.2 α).mpr ⟨B, hB⟩
  have hβδ := (h.1.conditions.2.2 β).mpr ⟨D, hD⟩
  rcases h.1.conditions.1.wellOrder.linear.compare α hαδ β hβδ with he | hα | hβα
  · have he := hZFC.1.eq_of_same_members α β he
    subst α
    have heB := h.1.conditions.2.1.2 β B D hB hD
    have heR := h.1.relations.2.1.2 β R V hR hV
    subst B; subst R
    exact row_pil_id_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) (h.1.stages β D V hD hV)
  · intro τ p K hK hτ hτK hp
    obtain_dep ⟨γ, A, E, X, Q, x, p₀, α₀, B₀, R₀, hγβ, hNγ, hA, hc, ha, hE, _, he, hQ, hx,
      hα₀, _, hR₀, hxp₀, hpp₀, hLow, hv, hs, _, _, _, hbound⟩ :=
      row_pr_limit_thread_l hZFC h.1 hN hFN hGN hωN hβ hβN hPast hD hV hα hαN hB hR hK hτ hτK hp
    have hγδ : M.mem γ δ := by
      by_cases he : γ = β
      · exact he.symm ▸ hβδ
      · have hγβ' := Structure.IsOrdinal.mem_of_properSubset hZFC.1 hc.1.1 hβ.1
          ⟨hγβ, fun hh => he (hZFC.1.eq_of_same_members γ β hh)⟩ (KP.difference_exists_d (ZF.modelsKP hZF) γ β)
        exact h.1.conditions.1.transitive β hβδ γ hγβ'
    obtain_dep ⟨P, hP⟩ := (h.1.conditions.2.2 γ).mp hγδ
    obtain_dep ⟨T, hT⟩ := (h.1.relations.2.2 γ).mp hγδ
    obtain_dep ⟨F', G', hF, hG, _, hl⟩ := row_iteration_limit_l hZF hω hRule h hc.1 hP hT
    have bound r (hr : M.mem r D) (hrN : M.mem r N) : Row_d M γ r :=
      hbound r hrN ((h.1.stages β D V hD hV).rows r hr) (h.2.1 β D hD r hr)
    obtain_dep ⟨q, hq, hqm, hpre⟩ := row_pr_master_fusion_l hZFC hω h.1 hD hV hP hT hγβ
      hF hG h.2.1 hl hc hQ hv hs hE.1 he bound
    have hαα₀ := (hc.1.1.mem (hA.output_mem_of_pairMember hα₀)).transitive.memberSubset (ha b α₀ hα₀)
    obtain_dep ⟨hpq, lower⟩ := row_pr_total_l hZF hω h.1 hD hV hP hT hγβ hF hG hl hc hQ hv hs hq hpre bound
      (hNγ α hαN hα) hB hR hτ hx hα₀ hR₀ hxp₀ hαα₀ hpp₀ hLow
    exact ⟨q, hqm.1, hpq, hqm, lower⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) β (hαβ β hβα)).elim

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Limit

section _merged_1_Induction
/-! # 任意内部序数上的完整 proper 区间迭代引理

以实际 Row_pil_stage 原公式作内部序数归纳。后继使用 N 对前驱的封闭与真实
相邻区间，极限使用已构造的内部序列和主融合；不对外部序数作良基递归。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_induction_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b U χ H N w v}
    (hRule : Row_rule_d I true ω φ ρ) (h : Row_iteration_d I true ω b φ ρ δ F G)
    (hU : Row_pr_family_d I δ F G b U) (hN : Hsub_d I ω χ H N) (hLift : Hlift_d M ω δ F G b χ H N w v)
    (hFN : M.mem F N) (hGN : M.mem G N) (hUN : M.mem U N) (hωN : M.mem ω N) :
    ∀ β, M.mem β N → Row_pil_stage_d I F G b N β := by
  have next := row_pr_family_pil_l hZFC h.1 hU hN hLift hFN hGN hUN
  have hN' := hN
  obtain_dep ⟨hω, hχ, _, hH, _, c, J, d, S, hM, hSub, hElem⟩ := hN'
  have same {α β B R D V} (he : α = β) (hB : Entry_d M α B F) (hR : Entry_d M α R G)
      (hD : Entry_d M β D F) (hV : Entry_d M β V G) : Row_pil_d I α B R b D V N := by
    subst β
    have heB := h.1.conditions.2.1.2 α B D hB hD
    have heR := h.1.relations.2.1.2 α R V hR hV
    subst D; subst V
    exact row_pil_id_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) (h.1.stages α B R hB hR)
  let η : Env M 4 := (((⟨fun _ => F, fun _ => F⟩ : Env M 1).push G).push b).push N
  let ψ : UnarySchema 4 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (row_pil_stage_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hψ β : ψ.denote η β ↔ M.mem β N → Row_pil_stage_d I F G b N β := by
    simp only [schema_eval, ψ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, row_pil_stage_sat_l I hZFC.1]
    rfl
  intro β hβN α B R D V hαN hαβ hB hR hD hV
  apply (hψ β).mp ?_ hβN α B R D V hαN hαβ hB hR hD hV
  -- 反例集合由实际原公式分离，故这里使用的是模型自身的序数归纳。
  apply (h.1.conditions.1.mem ((h.1.conditions.2.2 β).mpr ⟨D, hD⟩)).induction (fun ξ => ψ.denote η ξ)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ.neg η β
    exact ⟨C, fun ξ => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC ξ⟩
  · intro ξ hξ ih
    apply (hψ ξ).mpr
    intro hξN
    rcases Structure.IsOrdinal.classify hZFC.1 hξ with hz | hs | hl
    · intro α B R D V _ hαξ hB hR hD hV
      exact same (hZFC.1.eq_of_same_members α ξ (fun z => iff_of_false (fun ha => hz z (hαξ z ha)) (hz z))) hB hR hD hV
    · obtain_dep ⟨γ, hγ, hξγ⟩ := hs
      have hγN := selem_predecessor_l I hM.2 (ZF.h_transitive_l I hZF hH) hZF hω hSub hElem hξN hγ hξγ
      have prev := (hψ γ).mp (ih γ hξγ.predecessor_mem) hγN
      intro α B R D V hαN hαξ hB hR hD hV
      have hαδ := (h.1.conditions.2.2 α).mpr ⟨B, hB⟩
      have hξδ := (h.1.conditions.2.2 ξ).mpr ⟨D, hD⟩
      have hγδ := h.1.conditions.1.transitive ξ hξδ γ hξγ.predecessor_mem
      rcases h.1.conditions.1.wellOrder.linear.compare α hαδ ξ hξδ with he | ha | hξα
      · exact same (hZFC.1.eq_of_same_members α ξ he) hB hR hD hV
      · have hαγ : M.MemberSubset α γ := by
          rcases (hξγ α).mp ha with ha | he
          · exact hγ.transitive.memberSubset ha
          · exact fun z hz => (he z).mp hz
        obtain_dep ⟨C, hC⟩ := (h.1.conditions.2.2 γ).mp hγδ
        obtain_dep ⟨T, hT⟩ := (h.1.relations.2.2 γ).mp hγδ
        exact row_pil_comp_l hZF hω hχ.isLimitOrdinal hH hM.2 hSub hElem hγN hαγ
          (h.1.stages α B R hB hR) (h.1.stages γ C T hC hT).order
          (h.1.links α γ B R C T hB hR hC hT hαγ)
          (h.1.links γ ξ C T D V hC hT hD hV (fun z hz => (hξγ z).mpr (Or.inl hz)))
          (prev α B R C T hαN hαγ hB hR hC hT) (next γ ξ C T D V hγN hξγ hC hT hD hV)
      · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) ξ (hαξ ξ hξα)).elim
    · exact row_pr_limit_l hZFC hRule h hN hFN hGN hωN hl hξN
        (fun γ hγN hγξ => (hψ γ).mp (ih γ hγξ) hγN)

/-- 原公式 proper 规则与实际可数支撑迭代，一次返回共同 N 上全部内部区间。 -/
theorem row_iteration_pr_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b A}
    (hω : M.IsOmega ω) (hRule : Row_rule_d I true ω φ ρ) (hPr : Row_pr_rule_d I φ ρ)
    (h : Row_iteration_d I true ω b φ ρ δ F G) (ha : M.CardinalLessOrEqual I A ω) :
    ∃ χ H N, Hsub_d I ω χ H N ∧ M.MemberSubset A N ∧ M.mem δ N ∧
      ∀ β, M.mem β N → Row_pil_stage_d I F G b N β := by
  obtain_dep ⟨U, χ, H, N, w, v, J, hU, hN, hAN, hωN, hFN, hGN, hδN, _, hUN, _, hLift, _⟩ :=
    row_iteration_pr_prepare_l hZFC hω hRule hPr h ha
  exact_pack ⟨χ, H, N, hN, hAN, hδN, row_pr_induction_l hZFC hRule h hU hN hLift hFN hGN hUN hωN⟩

/-- 同时构造指定内部长度的迭代，并对任意内部可数种子提供完整区间装配。 -/
theorem row_iteration_pr_exists_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ}
    (hω : M.IsOmega ω) (hδ : M.IsOrdinal δ) (hRule : Row_rule_d I true ω φ ρ) (hPr : Row_pr_rule_d I φ ρ) :
    ∃ b F G, Row_iteration_d I true ω b φ ρ δ F G ∧
      ∀ A, M.CardinalLessOrEqual I A ω → ∃ χ H N,
        Hsub_d I ω χ H N ∧ M.MemberSubset A N ∧ M.mem δ N ∧
          ∀ β, M.mem β N → Row_pil_stage_d I F G b N β := by
  obtain_dep ⟨b, hb⟩ := KP.exists_empty (ZF.modelsKP hZF)
  obtain_dep ⟨F, G, h⟩ := row_iteration_l hZF hω hb hRule hδ
  exact ⟨b, F, G, h, fun _ ha => row_iteration_pr_l hZFC hω hRule hPr h ha⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Induction
