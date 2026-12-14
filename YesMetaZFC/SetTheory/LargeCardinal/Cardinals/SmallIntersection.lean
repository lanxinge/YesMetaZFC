import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 任意小指标集上的实际测度交

完备性原接口只接受序数长函数。给定任意 J 到 μ<λ 的实际单射，沿该单射
重新编号 J 上的测度一集合族，在编号像外填原载体，再调用同一个 U 的完备性。
重新编号由唯一函数图构造，不选择枚举或见证。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 在一个实际小指标集上构造精确的全交，所有集合仍属于原测度。 -/
theoremₛ nm_indexed_intersection_l (hZF : M.Models ZF) {κ σ U μ J e F}
    (hκU : M.mem κ U) (complete : Ed_complete_d σ κ U) (hμ : M.mem μ σ)
    (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e J μ)
    (family : Fn0_d J U F) :
    ∃ H, M.mem H U ∧ ∀ x, M.mem x H ↔
      M.mem x κ ∧ ∀ a A, Rd_entry_d a A F → M.mem x A := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  have single := (fn0_function_l (ZF.modelsKP hZF) family).1.2
  obtainₛ G, hG, read := ⟪ξ ∈ μ ↦ A ∈ U |
    (∃ a, Rd_entry_d(a, ξ, e) ∧ Rd_entry_d(a, A, F)) ∨ ((¬ ∃ a, Rd_entry_d(a, ξ, e)) ∧ A = κ)⟫ using I
  case total =>
    intro ξ _
    by_cases hx : ∃ a, Rd_entry_d a ξ e
    · obtain ⟨a, ha⟩ := hx
      obtain_dep ⟨A, _, hA⟩ := family.2.1 a (index.1.input_mem_of_pairMember ha)
      exact ⟨A, (.inl ⟨a, ha, hA⟩)⟩
    · exact ⟨κ, (.inr ⟨hx, rfl⟩)⟩
  case unique =>
    intro ξ _ A B ha hb
    rcases ha with ⟨a, hae, haF⟩ | ha
    · rcases hb with ⟨b, hbe, hbF⟩ | hb
      · have eq := index.2 a b ξ hae hbe
        exact single a A B haF (eq.symm ▸ hbF)
      · exact (hb.1 ⟨a, hae⟩).elim
    · rcases hb with ⟨b, hbe, _⟩ | hb
      · exact (ha.1 ⟨b, hbe⟩).elim
      · exact ha.2.trans hb.2.symm
  case bound =>
    intro ξ A _ ha
    rcases ha with ⟨a, _, hA⟩ | ⟨_, rfl⟩
    · exact (family.bound_l hA).2
    · exact hκU
  obtain_dep ⟨H, hHU, intersection⟩ := complete μ hμ G (fn0_of_function_l (ZF.modelsKP hZF) hG)
  refine ⟨H, hHU, fun x => (intersection x).trans ?_⟩
  apply and_congr_right
  intro hxκ
  constructor
  · intro hx a A ha
    obtain_dep ⟨ξ, hξ, he⟩ := index.1.2.2 a (family.bound_l ha).1
    have hξA : Rd_entry_d ξ A G := (read ξ A).mpr ⟨hξ, (.inl ⟨a, he, ha⟩)⟩
    balance [hx ξ, (family.bound_l ha).2]
  · intro hx ξ hξ A _ hξA
    rcases ((read ξ A).mp hξA).2 with ⟨a, _, ha⟩ | ⟨_, rfl⟩
    · balance [hx]
    · exact hxκ

end YesMetaZFC.SetTheory.LargeCardinal
