import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.SetTheory.SetConstruction
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.Tactic.ObtainDep

/-! # KP 中的 Σ₁ 收集与 Δ₁ 分离

矩阵始终携带实际 Δ₀ 证书。Σ₁ 关系以一个存在见证的正规形呈现；收集同时
界住输出和见证，不假定模型外部良基，也不使用全分离、幂集或选择。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

namespace Definitional.Project

/-- 矩阵的槽位依次是见证、输出、输入、其余参数。 -/
structure S1_binary (n : Nat) where
  matrix : Delta0UnarySchema (n + 2)

noncomputable def S1_binary.matrix_binary {n} (φ : S1_binary n) : Delta0BinarySchema (n + 1) where
  code := φ.matrix.code
  delta0 := φ.matrix.delta0

noncomputable def S1_binary.schema {n} (φ : S1_binary n) : BinarySchema n where
  code := .existsE φ.matrix.code

theorem S1_binary.sat_l {n} (φ : S1_binary n) (ρ : Env M n) (x y : M.Domain) :
    φ.schema.denote ρ x y ↔ ∃ w, φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w := Iff.rfl

noncomputable def S1_binary.matrix_m {n d} (φ : S1_binary n) (e : Fin n → Term d) (x y w : Term d) : Formula 1 d :=
  binary_pred_m φ.matrix_binary.toBinarySchema (Fin.cases x e) y w

@[simp] theorem S1_binary.matrix_closed_l {n d} (φ : S1_binary n) (e : Fin n → Term d) (x y w : Term d)
    (he : ∀ i, (e i).freeSupport = []) (hx : x.freeSupport = []) (hy : y.freeSupport = [])
    (hw : w.freeSupport = []) : (φ.matrix_m e x y w).FreeClosed :=
  binary_pred_closed_l _ _ _ _ (Fin.cases hx he) hy hw

theorem S1_binary.matrix_sat_l {n d} (φ : S1_binary n) (η : Env M d) (e : Fin n → Term d) (x y w : Term d) :
    Formula.satisfies η (φ.matrix_m e x y w) ↔
      φ.matrix_binary.toBinarySchema.denote
        ((⟨fun i => (e i).eval η, η.free⟩ : Env M n).push (x.eval η)) (y.eval η) (w.eval η) := by
  rw [S1_binary.matrix_m, binary_pred_sat_l]
  have he : (⟨fun i => (Fin.cases x e i : Term d).eval η, η.free⟩ : Env M (n+1)) =
      (⟨fun i => (e i).eval η, η.free⟩ : Env M n).push (x.eval η) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
  rw [he]

/-- 闭合矩阵只依赖代入的有限行；用项的值指定自由赋值。 -/
theorem S1_binary.matrix_anchor_l {n d} (φ : S1_binary n) (ρ : Env M d) (e : Fin n → Term d)
    (a b W o : Term d) :
    Formula.satisfies ρ (φ.matrix_m e a b W) ↔
      φ.matrix.toUnarySchema.denote
        (((⟨fun i => (e i).eval ρ, fun _ => o.eval ρ⟩ : Env M n).push (a.eval ρ)).push (b.eval ρ))
        (W.eval ρ) :=
  φ.matrix_sat_l ρ e a b W

/-- 每条 Δ₀ 关系都有实际 Σ₁ 表示；见证槽仅作存在量化。 -/
noncomputable def S1_binary.of_delta0 {n} (φ : Delta0BinarySchema n) : S1_binary n where
  matrix := {
    code := φ.code.reindex Fin.succ
    delta0 := by rw [ClosedFormula.erase_reindex]; exact φ.delta0.rename_l Fin.succ }

theorem S1_binary.of_delta0_sat_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (x y : M.Domain) :
    (S1_binary.of_delta0 φ).schema.denote ρ x y ↔ φ.toBinarySchema.denote ρ x y := by
  rw [S1_binary.sat_l]
  simp only [of_delta0, UnarySchema.denote_iff, ClosedFormula.erase_reindex]
  have hw (w : M.Domain) : Formula.satisfies (((ρ.push x).push y).push w) φ.code.erase.weaken ↔
      φ.toBinarySchema.denote ρ x y := by
    rw [BinarySchema.denote_iff, Definitional.Formula.weaken, Formula.satisfies_rename]
    rfl
  exact ⟨fun ⟨w, h⟩ => (hw w).mp h, fun h => ⟨x, (hw x).mpr h⟩⟩

end Definitional.Project

namespace KP

/-- 单次 Δ₀ 收集即可同时收集 Σ₁ 输出及其见证。 -/
theorem s1_collection_l (hKP : M.Models KP) {n} (φ : S1_binary n) (ρ : Env M n) (X : M.Domain)
    (ht : ∀ x, M.mem x X → ∃ y, φ.schema.denote ρ x y) :
    ∃ B, ∀ x, M.mem x X → ∃ y, M.mem y B ∧ ∃ w, M.mem w B ∧
      φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w := by
  let e : Fin (n + 3) → Fin (n + 4) := Fin.cases 0 (Fin.cases 1 (fun i => ⟨i.val + 3, by omega⟩))
  let ψ : Delta0BinarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [φ.matrix.code.closed]] Formula.existsMem .newest (Formula.existsMem (.bound 1) (φ.matrix.code.erase.rename e))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (φ.matrix.delta0.rename_l e)) }
  have he x v y w : ((((ρ.push x).push v).push y).push w).reindex e =
      ((ρ.push x).push y).push w := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩
  have hψ x v : ψ.toBinarySchema.denote ρ x v ↔ ∃ y, M.mem y v ∧ ∃ w, M.mem w v ∧
      φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w := by
    simp only [schema_eval, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_rename, he]
    rfl
  obtain ⟨C, hC⟩ := collection_exists_d hKP ψ ρ X (by
    intro x hx
    obtain_dep ⟨y, hy⟩ := ht x hx
    obtain_dep ⟨w, hw⟩ := (φ.sat_l ρ x y).mp hy
    obtain_dep ⟨v, hv⟩ := exists_pair hKP y w
    exact ⟨v, (hψ x v).mpr ⟨y, (hv y).mpr (Or.inl rfl), w, (hv w).mpr (Or.inr rfl), hw⟩⟩)
  obtain_dep ⟨B, hB⟩ := exists_union hKP C
  refine ⟨B, fun x hx => ?_⟩
  obtain_dep ⟨v, hv, hvψ⟩ := hC x hx
  obtain_dep ⟨y, hyv, w, hwv, hw⟩ := (hψ x v).mp hvψ
  exact ⟨y, (hB y).mpr ⟨v, hv, hyv⟩, w, (hB w).mpr ⟨v, hv, hwv⟩, hw⟩

/-- 互补的两条 Σ₁ 定义在任意集合上给出实际分离集。 -/
theorem d1_separation_l (hKP : M.Models KP) {n} (φ ψ : Delta0BinarySchema n)
    (ρ : Env M n) (X : M.Domain)
    (hc : ∀ x, M.mem x X → ((∃ w, φ.toBinarySchema.denote ρ x w) ↔
      ¬ ∃ w, ψ.toBinarySchema.denote ρ x w)) :
    ∃ Y, ∀ x, M.mem x Y ↔ M.mem x X ∧ ∃ w, φ.toBinarySchema.denote ρ x w := by
  classical
  let θ : Delta0BinarySchema n := {
    code := closedₛ[by simpa only [Definitional.Formula.FreeClosed] using And.intro φ.code.closed ψ.code.closed] .disj φ.code.erase ψ.code.erase
    delta0 := deltaₛ .disj φ.delta0 ψ.delta0 }
  have ht x w : θ.toBinarySchema.denote ρ x w ↔
      φ.toBinarySchema.denote ρ x w ∨ ψ.toBinarySchema.denote ρ x w := by
    simp only [schema_eval, θ, Formula.satisfies_disj_iff]
  obtain ⟨B, hB⟩ := collection_exists_d hKP θ ρ X (by
    intro x hx
    by_cases h : ∃ w, φ.toBinarySchema.denote ρ x w
    · exact h.elim fun w hw => ⟨w, (ht x w).mpr (Or.inl hw)⟩
    · obtain_dep ⟨w, hw⟩ := Classical.not_not.mp (fun hn => h ((hc x hx).mpr hn))
      exact ⟨w, (ht x w).mpr (Or.inr hw)⟩)
  let e : Fin (n + 2) → Fin (n + 3) := Fin.cases 0 (Fin.cases 1 (fun i => ⟨i.val + 3, by omega⟩))
  let δ : Delta0UnarySchema (n + 1) := {
    code := closedₛ[by simp -implicitDefEqProofs [φ.code.closed]] Formula.existsMem (.bound 1) (φ.code.erase.rename e)
    delta0 := deltaₛ .existsMem _ (φ.delta0.rename_l e) }
  have he x w : (((ρ.push B).push x).push w).reindex e = (ρ.push x).push w := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩
  have hδ x : δ.toUnarySchema.denote (ρ.push B) x ↔
      ∃ w, M.mem w B ∧ φ.toBinarySchema.denote ρ x w := by
    simp only [schema_eval, δ, Formula.satisfies_existsMem_iff, Formula.satisfies_rename, he]
    rfl
  obtain_dep ⟨Y, hY⟩ := separation_exists_d hKP δ (ρ.push B) X
  refine ⟨Y, fun x => (hY x).trans ?_⟩
  change (M.mem x X ∧ δ.toUnarySchema.denote (ρ.push B) x) ↔ _
  rw [hδ x]
  refine ⟨fun ⟨hx, w, _, hw⟩ => ⟨hx, w, hw⟩, fun ⟨hx, hp⟩ => ?_⟩
  obtain_dep ⟨w, hwB, hw⟩ := hB x hx
  exact ⟨hx, w, hwB, ((ht x w).mp hw).elim id (fun h => ((hc x hx).mp hp ⟨w, h⟩).elim)⟩

/-- Σ₁ 单值关系在集合上的精确像集；收集见证后只需一次 Δ₀ 分离。 -/
theorem s1_image_l (hKP : M.Models KP) {n} (φ : S1_binary n) (ρ : Env M n) (X : M.Domain)
    (ht : ∀ x, M.mem x X → ∃ y, φ.schema.denote ρ x y)
    (hu : ∀ x, M.mem x X → ∀ y z, φ.schema.denote ρ x y → φ.schema.denote ρ x z → y = z) :
    ∃ Y, ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ φ.schema.denote ρ x y := by
  obtain_dep ⟨B, hB⟩ := s1_collection_l hKP φ ρ X ht
  let e : Fin (n + 3) → Fin (n + 5) :=
    Fin.cases 0 (Fin.cases 2 (Fin.cases 1 (fun i => ⟨i.val + 5, by omega⟩)))
  let ψ : Delta0UnarySchema (n + 2) := {
    code := closedₛ[by simp -implicitDefEqProofs [φ.matrix.code.closed]] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2) (φ.matrix.code.erase.rename e))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (φ.matrix.delta0.rename_l e)) }
  let η := (ρ.push X).push B
  have he y x w : (((η.push y).push x).push w).reindex e = ((ρ.push x).push y).push w := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))), rfl⟩
  have hψ y : ψ.toUnarySchema.denote η y ↔ ∃ x, M.mem x X ∧ ∃ w, M.mem w B ∧
      φ.matrix.toUnarySchema.denote ((ρ.push x).push y) w := by
    simp only [schema_eval, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_rename, he]
    rfl
  obtain_dep ⟨Y, hY⟩ := separation_exists_d hKP ψ η B
  refine ⟨Y, fun y => (hY y).trans ?_⟩
  change (M.mem y B ∧ ψ.toUnarySchema.denote η y) ↔ _
  rw [hψ y]
  constructor
  · rintro ⟨_, x, hx, w, _, hw⟩
    exact ⟨x, hx, (φ.sat_l ρ x y).mpr ⟨w, hw⟩⟩
  · rintro ⟨x, hx, hy⟩
    obtain_dep ⟨z, hz, w, hwB, hw⟩ := hB x hx
    have heq := hu x hx y z hy ((φ.sat_l ρ x z).mpr ⟨w, hw⟩)
    subst z
    exact_pack ⟨hz, x, hx, w, hwB, hw⟩

theorem d0_image_l (hKP : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (X : M.Domain)
    (ht : ∀ x, M.mem x X → ∃ y, φ.toBinarySchema.denote ρ x y)
    (hu : ∀ x, M.mem x X → ∀ y z,
      φ.toBinarySchema.denote ρ x y → φ.toBinarySchema.denote ρ x z → y = z) :
    ∃ Y, ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ φ.toBinarySchema.denote ρ x y := by
  simpa only [S1_binary.of_delta0_sat_l] using
    s1_image_l hKP (S1_binary.of_delta0 φ) ρ X
      (fun x hx => (ht x hx).imp (fun y hy => (S1_binary.of_delta0_sat_l φ ρ x y).mpr hy))
      (fun x hx y z hy hz => hu x hx y z
        ((S1_binary.of_delta0_sat_l φ ρ x y).mp hy) ((S1_binary.of_delta0_sat_l φ ρ x z).mp hz))

end KP
end YesMetaZFC.SetTheory
