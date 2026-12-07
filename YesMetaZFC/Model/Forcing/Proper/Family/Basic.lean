import YesMetaZFC.Model.Forcing.Proper.Family.ClosedLift
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.Forcing.Reflection.Transitive
import YesMetaZFC.SetTheory.HereditaryCover

section _merged_0_IndexedHull
/-! # 全阶段共用的内部初等小模型

判定和选择各只构造一张实际图。一个 club 的两次闭包与地模型司寇伦闭包，
给出同一个 N；每个属于 N 的阶段都继承所需运算，不再逐阶段重新选择 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 在指定 club 内一次选取 N；其成员阶段的任何主条件都支持全内部 H(χ) 初等提升。 -/
theorem ng_indexed_club_l {ω χ X δ F G b C A} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hX : H_d I χ X)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G)
    (hB : ∀ i B, M.mem i δ → Entry_d M i B F → M.mem B X)
    (hC : Cc_club_d I ω X C) (hA : M.MemberSubset A X) (ha : M.CardinalLessOrEqual I A ω) :
    ∃ c J N d K, Smem_d I c X J ∧ Ssub_d I c d X J N K ∧ Selem_d I ω c d ∧
      M.MemberSubset A N ∧ M.mem N C ∧ M.CardinalLessOrEqual I N ω ∧
      ∀ i B R q, M.mem i δ → M.mem i N → Entry_d M i B F → Entry_d M i R G →
        ∀ (O : Cond_order_d M B R B), Mstr_d M B R B N q →
        ∀ U (hU : Generic_d M B R B U), U q → U b →
          let E := extension_l M hZF B R B U
          let J := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
          ∃ (e : M.Domain → E.Domain) (Y Z v c' T' d' S' : E.Domain),
            (∀ a t, Check_d M b a t → Qval_d M B R B U t (e a)) ∧
            (∀ a y, y ∈ e a ↔ ∃ s, M.mem s a ∧ e s = y) ∧ Function.Injective e ∧
            E.IsRegularCardinal J (e χ) ∧ H_d J (e χ) Y ∧
            (∀ x, x ∈ Y ↔ Ng_mem_d M B R B U X x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R B U N x) ∧
            E.IsOmega v ∧ E.TransitiveSet Y ∧ E.CardinalLessOrEqual J Z v ∧
            Smem_d J c' Y T' ∧ Ssub_d J c' d' Y T' Z S' ∧ Selem_d J v c' d' := by
  obtain_dep ⟨u, hu, huω⟩ := hω.1.1
  have hXtr := ZF.h_transitive_l I hZF hX
  have huX := hXtr ω (ZF.h_ordinal_l I hZF hχ.isLimitOrdinal hX hωχ) u huω
  obtain_dep ⟨A', hA'⟩ := KP.exists_insert (ZF.modelsKP hZF) A u
  have hA'X : M.MemberSubset A' X := fun x hx => ((hA' x).mp hx).elim (hA x) (fun he => he.symm ▸ huX)
  have ha' := ZF.countable_insert_l I hZF hω ha hA'
  obtain_dep ⟨c, J, hModel, hMem⟩ := smdl_membership_l I hZF ⟨u, huX⟩
  obtain_dep ⟨w, hw⟩ := check_exists_l M hZF.1 (check_ind_l M hZF) (check_ops_l M hZF) b ω
  obtain_dep ⟨V, hV⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨T, hT⟩ := ZF.exists_cartesianProduct hZF I V ω
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω X
  obtain_dep ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I T S
  have bounds i B hi hiB := ZF.h_subsets_l I hZF hχ.isLimitOrdinal hX (hB i B hi hiB)
  obtain_dep ⟨P, hP, hp⟩ := ng_joint_exists_l hZFC false ω δ F G b w D huX bounds
  obtain_dep ⟨Q, hQ, hq⟩ := ng_joint_exists_l hZFC true ω δ F G b w D huX bounds
  obtain_dep ⟨id, hid⟩ := ZF.exists_identityBijection hZF I ω
  have ht := ZF.countable_product_l I hZF hω (scode_countable_l I hZF hω hV) ⟨id, hid.1⟩ hT
  obtain_dep ⟨C₁, hC₁, h₁⟩ := ZFC.fc_club_refine_l I hZFC hω hS hD hP ht hC
  obtain_dep ⟨C₂, hC₂, h₂⟩ := ZFC.fc_club_refine_l I hZFC hω hS hD hQ ht hC₁
  obtain_dep ⟨N, d, K, hSub, hElem, hAN, hN₂⟩ := selem_club_hull_l I hZFC hω hModel hC₂ hA'X ha'
  have hN₁ := ((h₂ N).mp hN₂).1
  have hNC := ((h₁ N).mp hN₁).1
  have hNP := ((h₁ N).mp hN₁).2
  have hNQ := ((h₂ N).mp hN₂).2
  have hn := (hC.members N hNC).2
  have huN := hAN u ((hA' u).mpr (Or.inr rfl))
  refine_pack ⟨c, J, N, d, K, ⟨hModel, hMem⟩, hSub, hElem,
    (fun a ha => hAN a ((hA' a).mpr (Or.inl ha))), hNC, hn, ?_⟩
  intro i B R q hi hiN hiB hiR O hm U hU hqU hbU
  exact ng_closed_lift_l O hZFC hU hbU hω hχ hωχ hX (hB i B hi hiB) hSub.subset hn hw hF hG
    ⟨u, V, S, T, D, P, Q, ⟨hu, hV, hS, hT, hD, hP, hQ, hp, hq⟩, huN, hNP, hNQ⟩ hi hiN hiB hiR hm hqU

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_IndexedHull

section _merged_1_Basic
/-! # 整个阶段族的 H(χ) 与共同 N 一键装配

输入为实际的条件集、序关系两张函数图。H(χ)、可数子集 club、共同选择图
和内部初等 N 全部由原公理构造；同一 N 适用于其所有成员阶段及所有主条件。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem ng_family_hull_l {ω δ F G b A} (hω : M.IsOmega ω)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G) (ha : M.CardinalLessOrEqual I A ω) :
    ∃ χ X c J N d K, M.IsRegularCardinal I χ ∧ M.mem ω χ ∧ H_d I χ X ∧
      Smem_d I c X J ∧ Ssub_d I c d X J N K ∧ Selem_d I ω c d ∧
      M.MemberSubset A N ∧ M.CardinalLessOrEqual I N ω ∧
      M.mem F N ∧ M.mem G N ∧ M.mem δ N ∧ M.mem b N ∧
      ∀ i B R q, M.mem i δ → M.mem i N → Entry_d M i B F → Entry_d M i R G →
        ∀ (O : Cond_order_d M B R B), Mstr_d M B R B N q →
        ∀ U (hU : Generic_d M B R B U), U q → U b →
          let E := extension_l M hZF B R B U
          let J := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
          ∃ (e : M.Domain → E.Domain) (Y Z v c' T' d' S' : E.Domain),
            (∀ a t, Check_d M b a t → Qval_d M B R B U t (e a)) ∧
            (∀ a y, y ∈ e a ↔ ∃ s, M.mem s a ∧ e s = y) ∧ Function.Injective e ∧
            E.IsRegularCardinal J (e χ) ∧ H_d J (e χ) Y ∧
            (∀ x, x ∈ Y ↔ Ng_mem_d M B R B U X x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R B U N x) ∧
            E.IsOmega v ∧ E.TransitiveSet Y ∧ E.CardinalLessOrEqual J Z v ∧
            Smem_d J c' Y T' ∧ Ssub_d J c' d' Y T' Z S' ∧ Selem_d J v c' d' := by
  obtain ⟨A₁, h₁⟩ := KP.exists_insert (ZF.modelsKP hZF) A F
  obtain ⟨A₂, h₂⟩ := KP.exists_insert (ZF.modelsKP hZF) A₁ G
  obtain ⟨A₃, h₃⟩ := KP.exists_insert (ZF.modelsKP hZF) A₂ δ
  obtain ⟨A₄, h₄⟩ := KP.exists_insert (ZF.modelsKP hZF) A₃ b
  have ha₄ := ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
    (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω ha h₁) h₂) h₃) h₄
  obtain_dep ⟨χ, X, hχ, hωχ, hX, hA₄X⟩ := ZFC.h_cover_l I hZFC hω A₄
  have hXtr := ZF.h_transitive_l I hZF hX
  have hA₄ := hXtr A₄ hA₄X
  have hA₃ a ha := hA₄ a ((h₄ a).mpr (Or.inl ha))
  have hA₂ a ha := hA₃ a ((h₃ a).mpr (Or.inl ha))
  have hA₁ a ha := hA₂ a ((h₂ a).mpr (Or.inl ha))
  have hFX := hA₁ F ((h₁ F).mpr (Or.inr rfl))
  have hB i B (_ : M.mem i δ) (hiB : Entry_d M i B F) := (trans_entry_l hXtr hFX hiB).2
  obtain_dep ⟨C, hC, _⟩ := ZFC.cc_all_l I hZFC hω X
  obtain_dep ⟨c, J, N, d, K, hM, hSub, hElem, hAN, _, hn, hg⟩ :=
    ng_indexed_club_l hZFC hω hχ hωχ hX hF hG hB hC hA₄ ha₄
  have hA₃N a ha := hAN a ((h₄ a).mpr (Or.inl ha))
  have hA₂N a ha := hA₃N a ((h₃ a).mpr (Or.inl ha))
  have hA₁N a ha := hA₂N a ((h₂ a).mpr (Or.inl ha))
  exact_pack ⟨χ, X, c, J, N, d, K, hχ, hωχ, hX, hM, hSub, hElem,
    (fun a ha => hA₁N a ((h₁ a).mpr (Or.inl ha))), hn,
    hA₁N F ((h₁ F).mpr (Or.inr rfl)), hA₂N G ((h₂ G).mpr (Or.inr rfl)),
    hA₃N δ ((h₃ δ).mpr (Or.inr rfl)), hAN b ((h₄ b).mpr (Or.inr rfl)), hg⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Basic
