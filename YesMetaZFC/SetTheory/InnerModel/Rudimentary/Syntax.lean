import YesMetaZFC.SetTheory.Kuratowski
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # Jensen 有限基及保持传递性的一步运算

前九项按 Jensen《Basic Fine Structure Theory》定理 2.2.15 排列；后四项是
引理 2.3.2 的辅助运算。三元组固定为 (x,(y,z))，F₆ 读取第二坐标。
编号只是固定有限菜单；闭包长度不使用宿主 Nat，而由模型内部递归处理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

inductive Rd_sym where
  | pair | diff | prod | mid | last | union | range | mem | fibers
  | opair | triple | adj | fiber
  deriving DecidableEq

set_predicate Rd_entry_d / rd_entry_m (x y R) in M :=
  ⟪∃ p, kpair_sat_l(p, x, y) ∧ p ∈ R⟫

set_predicate Rd_triple_d / rd_triple_m (p x y z) in M :=
  ⟪∃ q, kpair_sat_l(q, y, z) ∧ kpair_sat_l(p, x, q)⟫

set_predicate Rd_fiber_d / rd_fiber_m (R y D) in M :=
  ⟪∀ x, x ∈ D ↔ Rd_entry_d(x, y, R)⟫

private set_predicate Rd_pair_mem_d / rd_pair_mem_m (x y t) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(t, x) ∨ Formula.satisfies_extensionalEq_iff_eq(t, y)⟫

private set_predicate Rd_diff_mem_d / rd_diff_mem_m (x y t) in M :=
  ⟪t ∈ x ∧ t ∉ y⟫

private set_predicate Rd_prod_mem_d / rd_prod_mem_m (x y t) in M :=
  ⟪∃ a b, a ∈ x ∧ b ∈ y ∧ kpair_sat_l(t, a, b)⟫

private set_predicate Rd_mid_mem_d / rd_mid_mem_m (x y t) in M :=
  ⟪∃ a b c, b ∈ x ∧ Rd_entry_d(a, c, y) ∧ Rd_triple_d(t, a, b, c)⟫

private set_predicate Rd_last_mem_d / rd_last_mem_m (x y t) in M :=
  ⟪∃ a b c, c ∈ x ∧ Rd_entry_d(a, b, y) ∧ Rd_triple_d(t, a, b, c)⟫

private set_predicate Rd_union_mem_d / rd_union_mem_m (x t) in M :=
  ⟪∃ a ∈ x, t ∈ a⟫

private set_predicate Rd_range_mem_d / rd_range_mem_m (x t) in M :=
  ⟪∃ a, Rd_entry_d(a, t, x)⟫

private set_predicate Rd_mem_mem_d / rd_mem_mem_m (x t) in M :=
  ⟪∃ a b, a ∈ x ∧ b ∈ x ∧ a ∈ b ∧ kpair_sat_l(t, a, b)⟫

private set_predicate Rd_fibers_mem_d / rd_fibers_mem_m (x y t) in M :=
  ⟪∃ b ∈ y, Rd_fiber_d(x, b, t)⟫

private set_predicate Rd_opair_mem_d / rd_opair_mem_m (x y t) in M :=
  ⟪Formula.satisfies_isSingleton_iff(t, x) ∨ pair_sat_l(t, x, y)⟫

private set_predicate Rd_triple_mem_d / rd_triple_mem_m (x y z t) in M :=
  ⟪Formula.satisfies_isSingleton_iff(t, x) ∨ (∃ p, kpair_sat_l(p, y, z) ∧ pair_sat_l(t, x, p))⟫

private set_predicate Rd_adj_mem_d / rd_adj_mem_m (x y z t) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(t, x) ∨ kpair_sat_l(t, y, z)⟫

def Rd_mem_d : Rd_sym → M.Domain → M.Domain → M.Domain → M.Domain → Prop
  | .pair, x, y, _, t => Rd_pair_mem_d x y t
  | .diff, x, y, _, t => Rd_diff_mem_d x y t
  | .prod, x, y, _, t => Rd_prod_mem_d x y t
  | .mid, x, y, _, t => Rd_mid_mem_d x y t
  | .last, x, y, _, t => Rd_last_mem_d x y t
  | .union, x, _, _, t => Rd_union_mem_d x t
  | .range, x, _, _, t => Rd_range_mem_d x t
  | .mem, x, _, _, t => Rd_mem_mem_d x t
  | .fibers, x, y, _, t => Rd_fibers_mem_d x y t
  | .opair, x, y, _, t => Rd_opair_mem_d x y t
  | .triple, x, y, z, t => Rd_triple_mem_d x y z t
  | .adj, x, y, z, t => Rd_adj_mem_d x y z t
  | .fiber, x, y, _, t => Rd_entry_d t y x

def rd_mem_m {n} : Rd_sym → Term n → Term n → Term n → Term n → Formula 1 n
  | .pair, x, y, _, t => rd_pair_mem_m x y t
  | .diff, x, y, _, t => rd_diff_mem_m x y t
  | .prod, x, y, _, t => rd_prod_mem_m x y t
  | .mid, x, y, _, t => rd_mid_mem_m x y t
  | .last, x, y, _, t => rd_last_mem_m x y t
  | .union, x, _, _, t => rd_union_mem_m x t
  | .range, x, _, _, t => rd_range_mem_m x t
  | .mem, x, _, _, t => rd_mem_mem_m x t
  | .fibers, x, y, _, t => rd_fibers_mem_m x y t
  | .opair, x, y, _, t => rd_opair_mem_m x y t
  | .triple, x, y, z, t => rd_triple_mem_m x y z t
  | .adj, x, y, z, t => rd_adj_mem_m x y z t
  | .fiber, x, y, _, t => rd_entry_m t y x

@[simp] theorem rd_mem_closed_l {n} (k : Rd_sym) (x y z t : Term n)
    (hx : x.freeSupport = []) (hy : y.freeSupport = []) (hz : z.freeSupport = []) (ht : t.freeSupport = []) :
    (rd_mem_m k x y z t).FreeClosed := by
  cases k <;> simp -implicitDefEqProofs [rd_mem_m, hx, hy, hz, ht]

theorem rd_mem_sat_l (hE : Extensional M) {n} (ρ : Env M n) (k : Rd_sym) (x y z t : Term n) :
    Formula.satisfies ρ (rd_mem_m k x y z t) ↔ Rd_mem_d k (x.eval ρ) (y.eval ρ) (z.eval ρ) (t.eval ρ) := by
  cases k
  · exact rd_pair_mem_sat_l hE ..
  · exact rd_diff_mem_sat_l ..
  · exact rd_prod_mem_sat_l hE ..
  · exact rd_mid_mem_sat_l hE ..
  · exact rd_last_mem_sat_l hE ..
  · exact rd_union_mem_sat_l ..
  · exact rd_range_mem_sat_l hE ..
  · exact rd_mem_mem_sat_l hE ..
  · exact rd_fibers_mem_sat_l hE ..
  · exact rd_opair_mem_sat_l hE ..
  · exact rd_triple_mem_sat_l hE ..
  · exact rd_adj_mem_sat_l hE ..
  · exact rd_entry_sat_l hE ..

variable (hE : Extensional M) (k : Rd_sym) in
/-- 所有运算均以唯一输出关系呈现，不选择模型中的集合对象。 -/
set_predicate Rd_fun_d / rd_fun_m (x y z w) in M using hE :=
  ⟪∀ t, t ∈ w ↔ rd_mem_sat_l[k] (x, y, z, t)⟫

theorem rd_fun_unique_l (hE : Extensional M) {k : Rd_sym} {x y z v w : M.Domain}
    (hv : Rd_fun_d k x y z v) (hw : Rd_fun_d k x y z w) : v = w :=
  hE.eq_of_same_members v w (fun t => (hv t).trans (hw t).symm)

end YesMetaZFC.SetTheory.InnerModel
