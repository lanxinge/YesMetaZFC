import YesMetaZFC.SetTheory.Stationary.FullFine

/-! # 全平稳集的实际二分性质

两个闭包要求先汇入一张实际有限元函数图；两个不同编号由细锥和空列默认值
进入闭点。单点载体直接由唯一点处理，空载体使用平稳性的显式非空条款。
二分性质只用 ZF，不选择任何无限族闭包函数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 对两个指定的实际有限元函数，共同闭点仍能在原平稳集中找到。 -/
theorem fs_joint_closed_l (hZF : M.Models ZF) {ω X S A F G : M.Domain} (hω : M.IsOmega ω)
    (hA : Fs_stationary_d I ω X S A) (hF : M.IsSetFunctionFromTo I F S X)
    (hG : M.IsSetFunctionFromTo I G S X) :
    ∃ a, M.mem a A ∧ Fs_closed_d I ω F a ∧ Fs_closed_d I ω G a := by
  classical
  obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
  have empty (Y : M.Domain) : M.IsSetFunctionFromTo I o o Y :=
    ⟨(Structure.IsSequenceOfLength.empty I ho).2.1,
      (Structure.IsSequenceOfLength.empty I ho).2.2, fun i hi => (ho i hi).elim⟩
  have hoS := (hA.1 o).mpr ⟨o, hoω, empty X⟩
  obtain_dep ⟨c₀, hc₀, _⟩ := hF.2.2 o hoS
  by_cases two : ∃ c₁, M.mem c₁ X ∧ c₁ ≠ c₀
  · obtain_dep ⟨c₁, hc₁, ne⟩ := two
    obtain_dep ⟨V, hV, fine⟩ := fs_fine_l I hZF hω hA hc₁
    obtain ⟨E, hE⟩ := ZF.exists_functionSpace hZF I S X
    let ρ : Env M 3 := ⟨Fin.cases c₀ (Fin.cases G (fun _ => F)), fun _ => X⟩
    let φ : BinarySchema 3 := {
      code := closedₛ .disj
        (.conj (Formula.extensionalEq (.bound 1) (.bound 2)) (Formula.extensionalEq .newest (.bound 4)))
        (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 3))) }
    have sat x H : φ.denote ρ x H ↔ (x = c₀ ∧ H = F) ∨ (x ≠ c₀ ∧ H = G) := by
      simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_neg_iff]
      rfl
    obtain_dep ⟨L, hL, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
      (source := X) (target := E) (by
        intro x _
        by_cases eq : x = c₀
        · exact ⟨F, (sat x F).mpr (Or.inl ⟨eq, rfl⟩)⟩
        · exact ⟨G, (sat x G).mpr (Or.inr ⟨eq, rfl⟩)⟩) (by
        intro x _ H K hH hK
        rcases (sat x H).mp hH with ⟨eq, rfl⟩ | ⟨ne, rfl⟩ <;>
          rcases (sat x K).mp hK with ⟨eq', rfl⟩ | ⟨ne', rfl⟩
        · rfl
        · exact (ne' eq).elim
        · exact (ne eq').elim
        · rfl)
      (fun x H _ hH => ((sat x H).mp hH).elim
        (fun h => h.2.symm ▸ (hE F).mpr hF) (fun h => h.2.symm ▸ (hE G).mpr hG))
    obtain_dep ⟨W, hW, read⟩ := fs_mux_exists_l I hZF hω hA.1 hE hL hc₀
    obtain_dep ⟨a, ha, closed⟩ := hV.2.2.2 W hW
    have hc₀a : M.mem c₀ a := closed o o c₀ hoω (empty a)
      ((read o c₀).mpr ⟨hoS, Or.inl ⟨ho, rfl⟩⟩)
    have hc₁a := ((fine a).mp ha).2
    have left := (graph c₀ F).mpr ⟨hc₀, (sat c₀ F).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    have right := (graph c₁ G).mpr ⟨hc₁, (sat c₁ G).mpr (Or.inr ⟨ne, rfl⟩)⟩
    exact ⟨a, ((fine a).mp ha).1,
      fs_mux_closed_l I hZF hω hA.1 read (hV.2.1 a ha) hc₀a left closed,
      fs_mux_closed_l I hZF hω hA.1 read (hV.2.1 a ha) hc₁a right closed⟩
  · have one x (hx : M.mem x X) : x = c₀ := Classical.byContradiction (fun ne => two ⟨x, hx, ne⟩)
    obtain_dep ⟨a, ha, hca⟩ := (Fs_stationary_d.union_l I hZF hω hA c₀).mp hc₀
    exact ⟨a, ha,
      fun _ _ x _ _ edge => (one x (hF.output_mem_of_pairMember edge)).symm ▸ hca,
      fun _ _ x _ _ edge => (one x (hG.output_mem_of_pairMember edge)).symm ▸ hca⟩

private theorem fs_avoider_l (hZF : M.Models ZF) {ω X S B u : M.Domain}
    (space : Fseq_space_d I ω X S) (members : ∀ a, M.mem a B → M.MemberSubset a X)
    (hu : M.mem u X) (no : ¬ Fs_stationary_d I ω X S B) :
    ∃ F, M.IsSetFunctionFromTo I F S X ∧ ∀ a, M.mem a B → ¬ Fs_closed_d I ω F a := by
  classical
  apply Classical.byContradiction
  intro none
  have meets F (hF : M.IsSetFunctionFromTo I F S X) : ∃ a, M.mem a B ∧ Fs_closed_d I ω F a :=
    Classical.byContradiction (fun bad => none ⟨F, hF, fun a ha closed => bad ⟨a, ha, closed⟩⟩)
  obtain_dep ⟨F, hF, _⟩ := ZF.exists_constantFunction hZF I (source := S) hu
  obtain_dep ⟨a, ha, _⟩ := meets F hF
  exact no ⟨space, members, ⟨a, ha⟩, meets⟩

/-- 实际二分中至少一半全平稳；没有把二择性列为额外假设。 -/
theorem fs_partition_l (hZF : M.Models ZF) {ω X S A B C : M.Domain} (hω : M.IsOmega ω)
    (hA : Fs_stationary_d I ω X S A) (sub : M.MemberSubset B A)
    (diff : ∀ a, M.mem a C ↔ M.mem a A ∧ ¬ M.mem a B) :
    Fs_stationary_d I ω X S B ∨ Fs_stationary_d I ω X S C := by
  classical
  have bmem a (ha : M.mem a B) := hA.2.1 a (sub a ha)
  have cmem a (ha : M.mem a C) := hA.2.1 a ((diff a).mp ha).1
  by_cases nonempty : ∃ u, M.mem u X
  · obtain ⟨u, hu⟩ := nonempty
    by_cases hB : Fs_stationary_d I ω X S B
    · exact Or.inl hB
    · apply Or.inr
      apply Classical.byContradiction
      intro hC
      obtain_dep ⟨F, hF, avoidB⟩ := fs_avoider_l I hZF hA.1 bmem hu hB
      obtain_dep ⟨G, hG, avoidC⟩ := fs_avoider_l I hZF hA.1 cmem hu hC
      obtain_dep ⟨a, ha, closedF, closedG⟩ := fs_joint_closed_l I hZF hω hA hF hG
      by_cases haB : M.mem a B
      · exact avoidB a haB closedF
      · exact avoidC a ((diff a).mpr ⟨ha, haB⟩) closedG
  · obtain ⟨a, ha⟩ := hA.2.2.1
    have closed F (hF : M.IsSetFunctionFromTo I F S X) : Fs_closed_d I ω F a :=
      fun _ _ x _ _ edge => (nonempty ⟨x, hF.output_mem_of_pairMember edge⟩).elim
    by_cases haB : M.mem a B
    · exact Or.inl ⟨hA.1, bmem, ⟨a, haB⟩, fun F hF => ⟨a, haB, closed F hF⟩⟩
    · have haC := (diff a).mpr ⟨ha, haB⟩
      exact Or.inr ⟨hA.1, cmem, ⟨a, haC⟩, fun F hF => ⟨a, haC, closed F hF⟩⟩

end YesMetaZFC.SetTheory.Stationary
