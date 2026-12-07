import YesMetaZFC.SetTheory.KP.Sigma1Operations

/-! # Σ₁ 组合子的见证矩阵

这里显式保留每层证书的集合界，供非可容许层中的局部见证装配与读取使用。
这些等价只展开实际正规形，不假定层内存在收集。
-/

namespace YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

theorem S1_binary.comp_matrix_l {n} (φ ψ : S1_binary n) (ρ : Env M n) (x y B : M.Domain) :
    (φ.comp ψ).matrix.toUnarySchema.denote ((ρ.push x).push y) B ↔
      ∃ z, M.mem z B ∧ ∃ w, M.mem w B ∧ ∃ v, M.mem v B ∧
        φ.matrix.toUnarySchema.denote ((ρ.push x).push z) w ∧
        ψ.matrix.toUnarySchema.denote ((ρ.push z).push y) v := by
  simp only [schema_read, S1_binary.comp, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, S1_binary.matrix_sat_l]
  rfl

theorem S1_binary.image_matrix_l {n} (φ : S1_binary n) (ρ : Env M n) (X Y B : M.Domain) :
    φ.image.matrix.toUnarySchema.denote ((ρ.push X).push Y) B ↔
      (∀ x, M.mem x X → ∃ y, M.mem y Y ∧ ∃ w, M.mem w B ∧
        φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w) ∧
      (∀ y, M.mem y Y → ∃ x, M.mem x X ∧ ∃ w, M.mem w B ∧
        φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w) := by
  simp only [schema_read, S1_binary.image, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, S1_binary.matrix_sat_l]
  rfl

theorem S1_binary.image_mono_l {n} (φ : S1_binary n) (ρ : Env M n) {X Y B T : M.Domain}
    (h : φ.image.matrix.toUnarySchema.denote ((ρ.push X).push Y) B) (hb : M.MemberSubset B T) :
    φ.image.matrix.toUnarySchema.denote ((ρ.push X).push Y) T := by
  obtain ⟨h, g⟩ := (φ.image_matrix_l ρ X Y B).mp h
  exact (φ.image_matrix_l ρ X Y T).mpr
    ⟨fun x hx => (h x hx).imp (fun y hy => ⟨hy.1, hy.2.imp (fun w hw => ⟨hb w hw.1, hw.2⟩)⟩),
      fun y hy => (g y hy).imp (fun x hx => ⟨hx.1, hx.2.imp (fun w hw => ⟨hb w hw.1, hw.2⟩)⟩)⟩

theorem S1_binary.pair_matrix_l (hE : Extensional M) {n} (φ ψ : S1_binary n) (ρ : Env M n) (x p B : M.Domain) :
    (φ.pair ψ).matrix.toUnarySchema.denote ((ρ.push x).push p) B ↔
      ∃ a, M.mem a B ∧ ∃ b, M.mem b B ∧ ∃ w, M.mem w B ∧ ∃ v, M.mem v B ∧
        φ.matrix.toUnarySchema.denote ((ρ.push x).push a) w ∧
        ψ.matrix.toUnarySchema.denote ((ρ.push x).push b) v ∧ KPair_d M p a b := by
  simp only [schema_read, S1_binary.pair, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    S1_binary.matrix_sat_l, kpair0_sat_l hE]
  rfl

theorem S1_binary.of_delta0_matrix_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (x y B : M.Domain) :
    (S1_binary.of_delta0 φ).matrix.toUnarySchema.denote ((ρ.push x).push y) B ↔ φ.toBinarySchema.denote ρ x y := by
  rw [UnarySchema.denote_iff, BinarySchema.denote_iff]
  change Formula.satisfies _ (φ.code.reindex Fin.succ).erase ↔ _
  rw [ClosedFormula.erase_reindex]
  change Formula.satisfies _ (φ.code.erase.rename Fin.succ) ↔ _
  rw [Formula.satisfies_rename]
  rfl

/-- 在给定输入集及见证界内查询输出；参数槽为 B、X、原参数。 -/
noncomputable def S1_binary.bounded_image_s {n} (φ : S1_binary n) : Delta0UnarySchema (n + 2) where
  code := closedₛ[by simp -implicitDefEqProofs] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2)
    (φ.matrix_m (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 1) (.bound 2) .newest))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (φ.matrix.delta0.bind_l _))
theorem S1_binary.bounded_image_sat_l {n} (φ : S1_binary n) (ρ : Env M n) (B X y : M.Domain) :
    φ.bounded_image_s.toUnarySchema.denote ((ρ.push X).push B) y ↔
      ∃ x, M.mem x X ∧ ∃ w, M.mem w B ∧ φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w := by
  simp only [schema_eval, S1_binary.bounded_image_s, Formula.satisfies_existsMem_iff, S1_binary.matrix_sat_l]
  rfl

end YesMetaZFC.SetTheory.Definitional.Project
