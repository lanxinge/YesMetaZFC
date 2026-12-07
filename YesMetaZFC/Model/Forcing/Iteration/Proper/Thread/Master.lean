import YesMetaZFC.Model.Forcing.Iteration.Proper.Thread.Fusion
import YesMetaZFC.Model.Forcing.Iteration.Proper.Prefix.Limit

section _merged_0_Realization
/-! # 实际融合对任意早期名称的完整尾部加强

截取该名称出现之后的真实共尾尾段，应用已证明的整列比较，再把极限限制比较
恢复为旧偏序中的字面加强。旧 N 条件的支撑界由内部模型序列装配提供。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_total_l {k ω δ F G b β D V γ P T F' G' N A E X Q q α B R τ p j x₀ γ₀ R₀ p₀}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hD : Entry_d M β D F) (hV : Entry_d M β V G) (hP : Entry_d M γ P F) (hT : Entry_d M γ T G)
    (hγβ : M.MemberSubset γ β) (hF : M.IsRestrictionOf I F' F γ) (hG : M.IsRestrictionOf I G' G γ)
    (hl : Row_limit_d I k ω γ F' G' γ P T)
    (hc : M.IsCofinalNondecreasingOrdinalSequence I A ω γ) (hQ : M.IsSetFunctionFromTo I Q ω X)
    (hv : ∀ i x, Entry_d M i x Q → Row_pr_thread_d I F G b D N A i x)
    (hs : ∀ i k x y, M.SuccessorOf k i → Entry_d M i x Q → Entry_d M k y Q →
      Row_pr_advance_d I F G b D V N A E i x y)
    (hq : M.mem q P)
    (hpre : ∀ i x ξ r σ, Entry_d M i x Q → Entry_d M i ξ A → KPair_d M x r σ → M.IsRestrictionOf I r q ξ)
    (hbound : ∀ r, M.mem r D → M.mem r N → Row_d M γ r)
    (hα : M.mem α γ) (hB : Entry_d M α B F) (hR : Entry_d M α R G) (hτ : Name_d M B τ)
    (hx₀ : Entry_d M j x₀ Q) (hγ₀ : Entry_d M j γ₀ A) (hR₀ : Entry_d M γ₀ R₀ G) (hxτ : KPair_d M x₀ p₀ τ)
    (hαγ : M.MemberSubset α γ₀) (hpp₀ : M.IsRestrictionOf I p p₀ α)
    (h₀ : Row_cut_lower_d I α B R b D N τ p γ₀ R₀ p₀) :
    M.IsRestrictionOf I p q α ∧ Row_quot_lower_d I α B R b D V N τ p q := by
  have hA := hc.isSetFunctionFromTo
  have inc : Cc_increasing_d I A := by
    intro i k ξ ζ hik hi hk
    rcases hc.isNondecreasing.2 i (hA.input_mem_of_pairMember hi) k (hA.input_mem_of_pairMember hk) hik ξ ζ hi hk with he | hlt
    · exact he ▸ (fun _ h => h)
    · exact (hc.1.1.mem (hA.output_mem_of_pairMember hk)).transitive.memberSubset hlt
  have idx i ξ (hi : Entry_d M i ξ A) : M.MemberSubset ξ β :=
    fun z hz => hγβ z (hc.1.1.transitive ξ (hA.output_mem_of_pairMember hi) z hz)
  have low := row_pr_bound_l hZF hω h hD hV hA inc idx hQ hv hs hB hR hτ hx₀ hγ₀ hR₀ hxτ hαγ hpp₀ h₀
  have hγδ := h.conditions.1.transitive.memberSubset ((h.conditions.2.2 γ).mpr ⟨P, hP⟩)
  have part := row_system_restrict_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) h hc.1.1 hγδ hF hG
  have l := h.links α γ B R P T hB hR hP hT (hc.1.1.transitive.memberSubset hα)
  have v := h.links γ β P T D V hP hT hD hV hγβ
  have hpq := hpp₀.comp_l (hpre j x₀ γ₀ p₀ τ hx₀ hγ₀ hxτ) hαγ
  obtain_dep ⟨J, W, _, hw, edge⟩ := row_pr_tail_l hZF hω h hc hQ (hQ.input_mem_of_pairMember hx₀) hv hs
  have hw' : Row_fusion_d I γ F' J W := ⟨hw.function, hw.domain, hw.subset, hw.cofinal, fun ξ r hr => by
    obtain_dep ⟨B, hB, hrB⟩ := hw.conditions ξ r hr
    exact ⟨B, (hF.2 ξ B).mpr ⟨hw.subset ξ ((hw.domain ξ).mpr ⟨r, hr⟩), hB⟩, hrB⟩, hw.coherent⟩
  have final := row_cut_fusion_l hZF part hl v l hα hw' hq hpq (fun ξ r hr => by
    obtain_dep ⟨i, x, σ, _, hi, hx, hr⟩ := (edge ξ r).mp hr
    exact hpre i x ξ r σ hx hi hr) (by
      intro ξ r S hr hSS
      obtain_dep ⟨i, x, σ, hji, hi, hx, hxr⟩ := (edge ξ r).mp hr
      obtain_dep ⟨B, hB, _⟩ := hw.conditions ξ r hr
      exact low i x ξ B S r σ hji hx hi hB ((hG.2 ξ S).mp hSS).2 hxr)
  exact ⟨hpq, row_cut_total_l hZF l v hq hpq final hbound⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Realization

section _merged_1_Master
/-! # 实际融合条件的主性

任意 N 内稠密集出现在内部枚举中。决定相应选择名称后，完整尾部比较给出
与该稠密集内 N 条件的共同加强；规范拼接的最大下界性质保持任意给定加强。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

section
variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_master_l {k ω δ F G b β D V γ P T F' G' N A E X Q q}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hD : Entry_d M β D F) (hV : Entry_d M β V G) (hP : Entry_d M γ P F) (hT : Entry_d M γ T G)
    (hγβ : M.MemberSubset γ β) (hF : M.IsRestrictionOf I F' F γ) (hG : M.IsRestrictionOf I G' G γ)
    (hl : Row_limit_d I k ω γ F' G' γ P T)
    (hc : M.IsCofinalNondecreasingOrdinalSequence I A ω γ) (hQ : M.IsSetFunctionFromTo I Q ω X)
    (hv : ∀ i x, Entry_d M i x Q → Row_pr_thread_d I F G b D N A i x)
    (hs : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
      Row_pr_advance_d I F G b D V N A E i x y)
    (hE : M.IsSetFunction I E)
    (he : ∀ U, M.mem U N → Dense_set_d M D V D U → ∃ i, M.mem i ω ∧ Entry_d M i U E)
    (hbound : ∀ r, M.mem r D → M.mem r N → Row_d M γ r)
    (hq : M.mem q P)
    (hpre : ∀ i x ξ r σ, Entry_d M i x Q → Entry_d M i ξ A → KPair_d M x r σ → M.IsRestrictionOf I r q ξ) :
    Mstr_d M D V D N q := by
  have s := h.stages β D V hD hV
  have link := h.links γ β P T D V hP hT hD hV hγβ
  have hqD := link.mem q hq
  have nz {r} (hr : M.mem r D) : r ≠ D := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hr)
  refine ⟨hqD, nz hqD, fun U hUN hUD r hr => ?_⟩
  obtain_dep ⟨i, hi, hiU⟩ := he U hUN hUD
  obtain_dep ⟨j, hj, hjω⟩ := hω.1.2 i hi
  obtain_dep ⟨x, _, hx⟩ := hQ.2.2 i hi
  obtain_dep ⟨y, _, hy⟩ := hQ.2.2 j hjω
  obtain_dep ⟨j', α, B, R, ξ, C, S, U', hj', hiα, hjξ, hB, hR, hC, hSS, hiU', hmove⟩ := hs i j x y hj hx hy
  have hej := hZF.1.eq_of_same_members j' j (fun z => (hj' z).trans (hj z).symm)
  subst j'
  have heU := hE.2 i U' U hiU' hiU
  subst U'
  obtain_dep ⟨p, τ, p', σ, K, ν, ζ, _, hyσ, hpp', hσ, hK, _, hζ, hσK, hσζ, _, hLow⟩ := hmove
  have hα := hc.value_mem hi hiα
  have hαξ : M.MemberSubset α ξ := by
    rcases hc.isNondecreasing.2 i hi j hjω hj.predecessor_mem α ξ hiα hjξ with he | hlt
    · exact he ▸ (fun _ h => h)
    · exact (hc.1.1.mem (hc.value_mem hjω hjξ)).transitive.memberSubset hlt
  obtain_dep ⟨hpq, lower⟩ := row_pr_total_l hZF hω h hD hV hP hT hγβ hF hG hl hc hQ hv hs hq hpre hbound
    hα hB hR hσ hy hjξ hSS hyσ hαξ hpp' hLow
  have a := h.stages α B R hB hR
  have k := h.links α β B R D V hB hR hD hV (fun z hz => hγβ z (hc.1.1.transitive α hα z hz))
  -- 在给定加强的原前缀之下决定稠密名称，反射得到同一个 N 中的真实稠密条件。
  obtain_dep ⟨v, hvB, hvr⟩ := k.restrict r hr.1
  have hvp : Below_d M B R B v p := ⟨hvB,
    (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hvB)), k.mono r q v p hr.1 hqD hvr hpq hr.2.2⟩
  obtain_dep ⟨c, hcv, u, v', ρ, hDec⟩ := row_quot_decide_l hK hσK v hvp
  have hcp := below_trans_l a.order hσK.1 hcv hvp
  have hDec' := hDec
  obtain_dep ⟨huD, huN, _, _, huρ, _, hσρ⟩ := hDec'
  have hρn := check_name_l M (check_range_l M hZF) a.base huρ
  have hζn := check_name_l M (check_range_l M hZF) a.base hζ
  have hρζ := mem_force_left_l a.order hZF hσ hρn hζn hσρ
    ((regular_mem_l a.order σ ζ).1 p c hσK.1 hcp hσζ)
  have huU := check_mem_reflect_l a.order hZF a.base huρ hζ ⟨hcp.1, hcp.2.1, a.top c hcp.1⟩ hρζ
  -- 同一决定前缀分别拼入原加强与融合；最大下界性质把后者的尾部比较传给前者。
  obtain_dep ⟨w, hw⟩ := row_splice_exists_l M hZF α c r
  obtain_dep ⟨w', hw'⟩ := row_splice_exists_l M hZF α c q
  obtain_dep ⟨hwD, hwr, hwc⟩ := k.splice r v c w hr.1 hvr hcv.1 hcv.2.2 hw
  have hw'D := (k.splice q p c w' hqD hpq hcp.1 hcp.2.2 hw').1
  have hww' := k.splice_glb q p c w' w hqD hpq hcp.1 hcp.2.2 hw' hwD
    (s.order.trans w r q hwD hr.1 hqD hwr hr.2.2) hwc
  exact_pack ⟨u, huU, huN, w, ⟨hwD, nz hwD, hwr⟩,
    s.order.trans w w' u hwD hw'D huD hww' (lower u v' ρ c hDec hcp w' hw')⟩

end

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 从实际递归图直接构造主融合；精确保留每个内部阶段的前缀。 -/
theorem row_pr_master_fusion_l {ω δ F G b β D V γ P T F' G' N A E X Q}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hD : Entry_d M β D F) (hV : Entry_d M β V G) (hP : Entry_d M γ P F) (hT : Entry_d M γ T G)
    (hγβ : M.MemberSubset γ β) (hF : M.IsRestrictionOf I F' F γ) (hG : M.IsRestrictionOf I G' G γ)
    (hS : Row_system_supp_d I true ω F) (hl : Row_limit_d I true ω γ F' G' γ P T)
    (hc : M.IsCofinalNondecreasingOrdinalSequence I A ω γ) (hQ : M.IsSetFunctionFromTo I Q ω X)
    (hv : ∀ i x, Entry_d M i x Q → Row_pr_thread_d I F G b D N A i x)
    (hs : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
      Row_pr_advance_d I F G b D V N A E i x y)
    (hE : M.IsSetFunction I E)
    (he : ∀ U, M.mem U N → Dense_set_d M D V D U → ∃ i, M.mem i ω ∧ Entry_d M i U E)
    (hbound : ∀ r, M.mem r D → M.mem r N → Row_d M γ r) :
    ∃ q, M.mem q P ∧ Mstr_d M D V D N q ∧
      ∀ i x ξ r σ, Entry_d M i x Q → Entry_d M i ξ A → KPair_d M x r σ → M.IsRestrictionOf I r q ξ := by
  have hγδ := h.conditions.1.transitive.memberSubset ((h.conditions.2.2 γ).mpr ⟨P, hP⟩)
  obtain_dep ⟨q, hq, hpre⟩ := row_pr_fuse_l hZFC hω h hγδ hF hG hS hl hc hQ hv hs
  exact ⟨q, hq, row_pr_master_l hZF hω h hD hV hP hT hγβ hF hG hl hc hQ hv hs hE he hbound hq hpre, hpre⟩

end
end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Master
