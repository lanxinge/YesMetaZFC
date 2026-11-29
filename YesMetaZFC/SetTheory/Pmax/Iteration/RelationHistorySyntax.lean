import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit

/-! # 双行迭代史的对象语言规格 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Il_pair_rows_native_d / il_pair_rows_m (B Q G Q' G' A F) in M using I, Z.1 satisfies il_pair_rows_read_l :=
  ⟪esp_function(A) ∧ esp_domain(B, A) ∧ esp_function(F) ∧ esp_domain(B, F) ∧
    (∀ i m f c X R d Y S, esp_entry(i, m, A) → esp_entry(i, f, F) →
      esp_entry(i, c, Q) → esp_entry(i, d, Q') → smdl_sat_l(c, X, R) → smdl_sat_l(d, Y, S) →
      m ∈ Y ∧ Formula.satisfies_isInjectionFromTo_iff(f, X, Y) ∧
      (∀ y, esp_entry(y, m, S) ↔ ∃ x, esp_entry(x, y, f)) ∧
      (∀ x y a b, esp_entry(x, a, f) → esp_entry(y, b, f) → (esp_entry(x, y, R) ↔ esp_entry(a, b, S)))) ∧
    (∀ i j g m n, It_map_d(G', i, j, g) → esp_entry(i, m, A) → esp_entry(j, n, A) → esp_entry(m, n, g)) ∧
    (∀ i j g h f f', It_map_d(G, i, j, g) → It_map_d(G', i, j, h) → esp_entry(i, f, F) → esp_entry(j, f', F) →
      ∀ x y a b, esp_entry(x, y, g) → esp_entry(x, a, f) → esp_entry(a, b, h) → esp_entry(y, b, f'))⟫

/-- 一阶公式完整读取比较图的满像、成员保持与全部交换律。 -/
theorem il_pair_rows_sat_l {n} (ρ : Env M n) (B Q G Q' G' A F : Term n) :
    Formula.satisfies ρ (il_pair_rows_m B Q G Q' G' A F) ↔
      Il_pair_rows_d I (B.eval ρ) (Q.eval ρ) (G.eval ρ) (Q'.eval ρ) (G'.eval ρ) (A.eval ρ) (F.eval ρ) := by
  rw [il_pair_rows_read_l Z]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun h =>
    ⟨h.marker,h.marker_domain,h.factor,h.factor_domain,h.row,h.marker_move,h.commute⟩⟩

set_predicate Il_paired_diagram_d / il_paired_diagram_m (ω α T Q G Q' G' A F) in M using Z satisfies il_paired_diagram_read_l :=
  ⟪it_diagram_sat_l(ω, α, T, Q, G) ∧ it_diagram_sat_l(ω, α, T, Q', G') ∧ il_pair_rows_sat_l(α, Q, G, Q', G', A, F)⟫

end YesMetaZFC.SetTheory.Pmax
