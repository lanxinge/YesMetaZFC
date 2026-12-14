import YesMetaZFC.Model.Forcing.Iteration.Proper.Thread.Bounds
import YesMetaZFC.Model.Forcing.Iteration.Fusion.Syntax
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Model.Forcing.Iteration.Fusion.Basic

section _merged_0_Tail
/-! # 实际主前缀序列的任意共尾尾段

先在内部 ω 中截取指定指标之后的尾段，再按阶段重编号。全部前缀一致性消除
重复阶段的歧义；最小原像编号给出可数性，因此此步只需 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ row_pr_tail_l {ω δ F G b D V N A γ E X Q j}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hc : M.IsCofinalNondecreasingOrdinalSequence I A ω γ)
    (hQ : M.IsSetFunctionFromTo I Q ω X) (hj : M.mem j ω)
    (hv : ∀ i x, Entry_d M i x Q → Row_pr_thread_d I F G b D N A i x)
    (hs : ∀ i k x y, M.SuccessorOf k i → Entry_d M i x Q → Entry_d M k y Q →
      Row_pr_advance_d I F G b D V N A E i x y) :
    ∃ J W, M.CardinalLessOrEqual I J ω ∧ Row_fusion_d I γ F J W ∧
      ∀ α p, Entry_d M α p W ↔ ∃ i x τ,
        (M.mem j i ∨ j = i) ∧ Entry_d M i α A ∧ Entry_d M i x Q ∧ KPair_d M x p τ := by
  have hA := hc.isSetFunctionFromTo
  have inc : Cc_increasing_d I A := by
    intro i k α β hik hi hk
    rcases hc.isNondecreasing.2 i (hA.input_mem_of_pairMember hi) k (hA.input_mem_of_pairMember hk) hik α β hi hk with he | hlt
    · exact he ▸ (fun _ h => h)
    · exact (hc.1.1.mem (hA.output_mem_of_pairMember hk)).transitive.memberSubset hlt
  have coh := row_pr_coherent_l hZF hω h hA inc hQ hv hs
  obtainₛ L, hL := ⟪i ∈ ω | (j ∈ i ∨ j = i)⟫
  obtainₛ A', ha := ⟪A ↾ L⟫ using I
  have hA' := ha.isSetFunctionFromTo hA (fun i hi => ((hL i).mp hi).1)
  obtainₛ J, hJ := ⟪ranₛ(A')⟫
  have hAJ : M.IsSetFunctionFromTo I A' L J := ⟨hA'.1, hA'.2.1, fun i hi => by
    obtain_dep ⟨α, _, hiα⟩ := hA'.2.2 i hi
    exact ⟨α, (hJ α).mpr ⟨i, hiα⟩, hiα⟩⟩
  obtainₛ f, hf := ⟪L ↪ ω⟫ using I via (fun i hi => ((hL i).mp hi).1)
  have hCount := ZF.ordinal_image_bound_l I hZF (hω.isOrdinal (ZF.modelsKP hZF)) ⟨f, hf⟩ hAJ (by
    intro α hα
    obtain_dep ⟨i, hi⟩ := (hJ α).mp hα
    exact ⟨i, hA'.input_mem_of_pairMember hi, hi⟩)
  have sub α (hα : M.mem α J) : M.mem α γ := by
    obtain_dep ⟨i, hi⟩ := (hJ α).mp hα
    exact hA'.output_mem_of_pairMember hi
  have cofinal z (hz : M.mem z γ) : ∃ α, M.mem α J ∧ M.mem z α := by
    obtain_dep ⟨K, hK, hu⟩ := hc.isLimit.2.2
    obtain_dep ⟨α, hα, hzα⟩ := (hu z).mp hz
    obtain_dep ⟨i, hi⟩ := (hK α).mp hα
    have hiω := hA.input_mem_of_pairMember hi
    have pick k (hk : M.mem k ω) (hik : M.mem i k ∨ i = k) (hjk : M.mem j k ∨ j = k) :
        ∃ β, M.mem β J ∧ M.mem z β := by
      obtain_dep ⟨β, _, hkβ⟩ := hA.2.2 k hk
      refine ⟨β, (hJ β).mpr ⟨k, (ha.2 k β).mpr ⟨(hL k).mpr ⟨hk, hjk⟩, hkβ⟩⟩, ?_⟩
      rcases hik with hik | rfl
      · balance [inc]
      · exact hA.1.2 i α β hi hkβ ▸ hzα
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i hiω j hj with he | hij | hji
    · exact pick j hj (Or.inr (hZF.1.eq_of_same_members i j he)) (Or.inr rfl)
    · exact pick j hj (Or.inl hij) (Or.inr rfl)
    · exact pick i hiω (Or.inr rfl) (Or.inl hji)
  obtainₛ Y, hY, W, hW, hw := ⟪α ∈ J ↦ p |
    ∃ i x τ, i ∈ L ∧ Entry_d(i, α, A) ∧ Entry_d(i, x, Q) ∧ KPair_d(x, p, τ)⟫ using I
  case total =>
    intro α hα
    obtain_dep ⟨i, hi⟩ := (hJ α).mp hα
    obtain ⟨hiL, hiα⟩ := (ha.2 i α).mp hi
    obtain_dep ⟨x, _, hx⟩ := hQ.2.2 i ((hL i).mp hiL).1
    obtain_dep ⟨_, _, _, _, _, _, p, τ, _, hxp, _⟩ := hv i x hx
    exact ⟨p, ⟨i, x, τ, hiL, hiα, hx, hxp⟩⟩
  case unique =>
    intro α _ p q hp hq
    obtain_dep ⟨i, x, τ, _, hiα, hix, hxp⟩ := hp
    obtain_dep ⟨k, y, σ, _, hkα, hky, hyq⟩ := hq
    have hpq := coh i k x y α α p τ q σ hix hky hiα hkα hxp hyq (fun _ h => h)
    have hqq := coh k k y y α α q σ q σ hky hky hkα hkα hyq hyq (fun _ h => h)
    exact hpq.eq hZF.1 hqq
  have edge α p : Entry_d M α p W ↔ ∃ i x τ,
      (M.mem j i ∨ j = i) ∧ Entry_d M i α A ∧ Entry_d M i x Q ∧ KPair_d M x p τ := by
    constructor
    · intro hp
      obtain_dep ⟨i, x, τ, hi, hα, hx, hp⟩ := ((hw α p).mp hp).2
      exact_pack ⟨i, x, τ, ((hL i).mp hi).2, hα, hx, hp⟩
    · rintro ⟨i, x, τ, hi, hα, hx, hp⟩
      have hiL := (hL i).mpr ⟨hQ.input_mem_of_pairMember hx, hi⟩
      exact (hw α p).mpr ⟨(hJ α).mpr ⟨i, (ha.2 i α).mpr ⟨hiL, hα⟩⟩, ⟨i, x, τ, hiL, hα, hx, hp⟩⟩
  refine ⟨J, W, hCount, ⟨hW.1, hW.2.1, sub, cofinal, ?_, ?_⟩, edge⟩
  · intro α p hp
    obtain_dep ⟨i, x, τ, _, hα, hx, hxp⟩ := (edge α p).mp hp
    obtain_dep ⟨β, B, R, hβ, hB, _, p', τ', _, hxp', hpm, _⟩ := hv i x hx
    have he := hA.1.2 i β α hβ hα
    obtain_dep ⟨hep, _⟩ := kpair_injective_l M hxp' hxp
    exact ⟨B, he ▸ hB, hep ▸ hpm.1⟩
  · intro α β p q hp hq hαβ
    obtain_dep ⟨i, x, τ, _, hiα, hx, hxp⟩ := (edge α p).mp hp
    obtain_dep ⟨k, y, σ, _, hkβ, hy, hyq⟩ := (edge β q).mp hq
    balance [coh]

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Tail

section _merged_1_Fusion
/-! # 实际递归序列的融合条件

把零指标之后的全部状态按阶段重编号，在同步截取的实际阶段系统上融合。
返回的条件精确保留原内部序列的每个主前缀，重复阶段不会改变结果。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ row_pr_fuse_l {ω δ F G b γ F' G' P T D V N A E X Q}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b) (hγδ : M.MemberSubset γ δ)
    (hF : M.IsRestrictionOf I F' F γ) (hG : M.IsRestrictionOf I G' G γ)
    (hS : Row_system_supp_d I true ω F)
    (hl : Row_limit_d I true ω γ F' G' γ P T)
    (hc : M.IsCofinalNondecreasingOrdinalSequence I A ω γ)
    (hQ : M.IsSetFunctionFromTo I Q ω X)
    (hv : ∀ i x, Entry_d M i x Q → Row_pr_thread_d I F G b D N A i x)
    (hs : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
      Row_pr_advance_d I F G b D V N A E i x y) :
    ∃ q, M.mem q P ∧ ∀ i x α p τ, Entry_d M i x Q → Entry_d M i α A → KPair_d M x p τ →
      M.IsRestrictionOf I p q α := by
  have part := row_system_restrict_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) h hc.1.1 hγδ hF hG
  obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
  obtain_dep ⟨J, W, hJ, hw, edge⟩ := row_pr_tail_l hZF hω h hc hQ hoω hv hs
  have hw' : Row_fusion_d I γ F' J W := {
    function := hw.function
    domain := hw.domain
    subset := hw.subset
    cofinal := hw.cofinal
    conditions := fun α p hp => by
      obtain_dep ⟨B, hB, hpB⟩ := hw.conditions α p hp
      exact ⟨B, (hF.2 α B).mpr ⟨hw.subset α ((hw.domain α).mpr ⟨p, hp⟩), hB⟩, hpB⟩
    coherent := hw.coherent }
  obtain_dep ⟨q, hq, _, hpre, _⟩ := row_fusion_l hZFC part hω (fun α B hB => hS α B ((hF.2 α B).mp hB).2) hl hw' hJ
  refine ⟨q, hq, fun i x α p τ hx hα hxp => ?_⟩
  have hi := hQ.input_mem_of_pairMember hx
  have he : M.mem o i ∨ o = i := by
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare o hoω i hi with he | hoi | hio
    · exact Or.inr (hZFC.1.eq_of_same_members o i he)
    · exact Or.inl hoi
    · exact (ho i hio).elim
  exact (hpre α p ((edge α p).mpr ⟨i, x, τ, he, hα, hx, hxp⟩)).1

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Fusion
