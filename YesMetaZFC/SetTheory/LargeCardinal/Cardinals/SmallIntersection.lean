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
theorem nm_indexed_intersection_l (hZF : M.Models ZF) {κ σ U μ J e F : M.Domain}
    (hκU : M.mem κ U) (complete : Ed_complete_d σ κ U) (hμ : M.mem μ σ)
    (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e J μ)
    (family : Fn0_d J U F) :
    ∃ H, M.mem H U ∧ ∀ x, M.mem x H ↔
      M.mem x κ ∧ ∀ a A, Rd_entry_d a A F → M.mem x A := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 3 := {
    code := closedₛ .disj
      (.existsE (.conj (rd_entry0_m .newest (.bound 2) (.bound 5))
        (rd_entry0_m .newest (.bound 1) (.bound 3))))
      (.conj (.neg (.existsE (rd_entry0_m .newest (.bound 2) (.bound 5))))
        (Formula.extensionalEq .newest (.bound 3))) }
  let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases κ (fun _ => e)), fun _ => κ⟩
  have sat ξ A : φ.denote ρ ξ A ↔
      (∃ a, Rd_entry_d a ξ e ∧ Rd_entry_d a A F) ∨
        ((¬ ∃ a, Rd_entry_d a ξ e) ∧ A = κ) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  have single := (fn0_function_l (ZF.modelsKP hZF) family).1.2
  obtain_dep ⟨G, hG, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := μ) (target := U) (by
      intro ξ _
      by_cases hx : ∃ a, Rd_entry_d a ξ e
      · obtain ⟨a, ha⟩ := hx
        obtain_dep ⟨A, _, hA⟩ := family.2.1 a (index.1.input_mem_of_pairMember ha)
        exact ⟨A, (sat ξ A).mpr (.inl ⟨a, ha, hA⟩)⟩
      · exact ⟨κ, (sat ξ κ).mpr (.inr ⟨hx, rfl⟩)⟩)
    (by
      intro ξ _ A B ha hb
      rcases (sat ξ A).mp ha with ⟨a, hae, haF⟩ | ha
      · rcases (sat ξ B).mp hb with ⟨b, hbe, hbF⟩ | hb
        · have eq := index.2 a b ξ hae hbe
          exact single a A B haF (eq.symm ▸ hbF)
        · exact (hb.1 ⟨a, hae⟩).elim
      · rcases (sat ξ B).mp hb with ⟨b, hbe, _⟩ | hb
        · exact (ha.1 ⟨b, hbe⟩).elim
        · exact ha.2.trans hb.2.symm)
    (by
      intro ξ A _ ha
      rcases (sat ξ A).mp ha with ⟨a, _, hA⟩ | ⟨_, rfl⟩
      · exact (family.bound_l hA).2
      · exact hκU)
  obtain_dep ⟨H, hHU, intersection⟩ := complete μ hμ G (fn0_of_function_l (ZF.modelsKP hZF) hG)
  refine ⟨H, hHU, fun x => (intersection x).trans ?_⟩
  apply and_congr_right
  intro hxκ
  constructor
  · intro hx a A ha
    obtain_dep ⟨ξ, hξ, he⟩ := index.1.2.2 a (family.bound_l ha).1
    have hξA : Rd_entry_d ξ A G := (read ξ A).mpr ⟨hξ, (sat ξ A).mpr (.inl ⟨a, he, ha⟩)⟩
    exact hx ξ hξ A (family.bound_l ha).2 hξA
  · intro hx ξ hξ A _ hξA
    rcases (sat ξ A).mp ((read ξ A).mp hξA).2 with ⟨a, _, ha⟩ | ⟨_, rfl⟩
    · exact hx a A ha
    · exact hxκ

end YesMetaZFC.SetTheory.LargeCardinal
