import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 有限序列编号表的内部递归

一步编号表始终由有界分离构造，再由原 ZF 超限递归得到整个 ω 序列。
零层和后继层的解码不使用外部长度归纳。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

namespace ZF

/-- 任意字母表的全部内部有限序列组成实际集合。 -/
theoremₛ fseq_space_exists_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω) (X : M.Domain) :
    ∃ S, Fseq_space_d I ω X S := by
  obtainₛ D, hD := ⟪ω × X⟫ using I
  obtainₛ U, hU := ⟪𝒫(D)⟫
  obtainₛ S, hS := ⟪F ∈ U | ∃ n ∈ ω, F :[_] n ⟶ X⟫ using I
  refine ⟨S, fun F => (hS F).trans ?_⟩
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain_dep ⟨n, hn, hF⟩ := h
  apply (hU F).mpr
  intro p hp
  obtain_dep ⟨i, x, hc⟩ := hF.1.1 p hp
  have hi : M.PairMember I i x F := ⟨p, hc, hp⟩
  exact (hD p).mpr ⟨i, by balance [hω.transitive, ZF.modelsKP, hF.input_mem_of_pairMember] ,
    x, hF.output_mem_of_pairMember hi, hc⟩

theoremₛ fseq_step_exists_l (hZF) (κ X S Q J H : M.Domain) :
    ∃ K, Fseq_step_d I κ X S Q J H K := by
  obtainₛ U, hU := ⟪S ∪ κ⟫
  obtainₛ K, hK, hk := ⟪F, z ∈ U | F ∈ S ∧ z ∈ κ ∧ Fseq_at_d(X, Q, J, H, F, z)⟫ using I
  refine ⟨K, hK.1, fun F z => (hk F z).trans ?_⟩
  exact ⟨fun h => h.2.2, fun h =>
    ⟨(hU F).mpr (Or.inl h.1), (hU z).mpr (Or.inr h.2.1), h⟩⟩

/-- 全部编号层统一来自一条实际 ω 递归，尚不预设编号性质。 -/
theoremₛ fseq_recursion_l (hZF) .. (hω κ X S Q J) :
    ∃ H, M.IsRecursiveSequence I (Fseq_step_d I κ X S Q J) H ω := by
  have ho := fseq_op_l I hZF.1 κ X S Q J
  have hc : M.IsClassFunctionOnTransfiniteSequences I ((fseq_step_s (𝒞 := 𝒞)).denote (fseq_env_l κ X S Q J)) := by
    rw [ho]
    intro P _
    obtain ⟨K, hK⟩ := fseq_step_exists_l I hZF κ X S Q J P
    exact ⟨K, hK, fun L hL => hL.1.eq_of_pairMember_iff hZF.1 hK.1
      (fun F z => (hL.2 F z).trans (hK.2 F z).symm)⟩
  obtain ⟨H, hH⟩ := recursiveSequence_exists hZF I (fseq_env_l κ X S Q J) (fseq_step_s (𝒞 := 𝒞)) hc (hω.isOrdinal (ZF.modelsKP hZF))
  exact ⟨H, by simpa only [ho] using hH⟩

end ZF

theoremₛ fseq_at_zero_l (hE : Extensional M) {X Q J H n} (hd : M.IsDomainOf I n H)
    (hn : ∀ i, ¬ M.mem i n) (F z : M.Domain) :
    Fseq_at_d I X Q J H F z ↔ M.IsSetFunctionFromTo I F n X ∧ ∀ i, ¬ M.mem i z := by
  constructor
  · rintro ⟨m, hm, hF, he | ⟨i, L, hi, _⟩⟩
    · have hh := hm.eq hE hd
      subst m
      exact ⟨hF, he.2⟩
    · have hh := hm.eq hE hd
      subst m
      exact (hn i hi.predecessor_mem).elim
  · exact fun ⟨hF, hz⟩ => ⟨n, hd, hF, Or.inl ⟨hn, hz⟩⟩

theoremₛ fseq_at_succ_l (hE) {X Q J H n m L}
    (hd) (hH : M.IsSetFunction I H) (hm : M.IsOrdinal m)
    (hn : M.SuccessorOf n m) (hL : M.PairMember I m L H) (F z) :
    Fseq_at_d I X Q J H F z ↔ M.IsSetFunctionFromTo I F n X ∧ Fseq_snoc_d I Q J L m F z := by
  constructor
  · rintro ⟨s, hs, hF, he | ⟨i, K, hi, hK, hz⟩⟩
    · have hh := hs.eq hE hd
      subst s
      exact (he.1 m hn.predecessor_mem).elim
    · have hh := hs.eq hE hd
      subst s
      have hh := hn.predecessor_eq hE hm hi
      subst i
      have hh := hH.2 m K L hK hL
      subst K
      exact ⟨hF, hz⟩
  · exact fun ⟨hF, hz⟩ => ⟨n, hd, hF, Or.inr ⟨m, L, hn, hL, hz⟩⟩

end YesMetaZFC.SetTheory
