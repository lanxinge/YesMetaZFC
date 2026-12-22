import YesMetaZFC.Model.SetTheory.LevyReflection.SelectionGraph
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch

/-! # 搜索迭代树分支所需的二元条件

A 中的名字按 p 投影到树上，E 和 R 比较相容节点上的名字。
取 V = Y ∪ {Y}，W = V ∪ {V}。标记 V 表示不在所选尾段，
标记 Y 表示在尾段中但落在指定传递初段之外。其余标记为初段中的实际值。

H 指定须取的个别值，L 中的名字一旦在尾段就必须落入初段。
P、Q 给出要同时比对的一元谓词。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

set_predicate Itb_value_d / itb_value_m (Y V P Q L H x a) in M :=
  ⟪(∀ z ∈ Y, rd_entry0_sat_l(x,z,H) → Formula.satisfies_extensionalEq_iff_eq(a,z)) ∧
    (a ∈ V → x ∈ L → a ∈ Y) ∧ (a ∈ Y → (x ∈ P ↔ a ∈ Q))⟫

theoremₛ itb_value_delta_l {n} (Y V P Q L H x a : Term n) :
    (itb_value_m Y V P Q L H x a).IsDelta0 :=
  .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))
    (.conj (.imp (.mem ..) (.imp (.mem ..) (.mem ..))) (.imp (.mem ..) (.iff (.mem ..) (.mem ..))))

set_predicate Itb_order_d / itb_order_m (α T p V x a y b) in M :=
  ⟪∀ i ∈ α, ∀ j ∈ α, rd_entry0_sat_l(x,i,p) → rd_entry0_sat_l(y,j,p) → b ∈ V →
    (rd_entry0_sat_l(i,j,T) → a ∈ V) ∧
    (a ∈ V → rd_entry0_sat_l(i,j,T) ∨ rd_entry0_sat_l(j,i,T))⟫

theoremₛ itb_order_delta_l {n} (α T p V x a y b : Term n) :
    (itb_order_m α T p V x a y b).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.imp (.mem ..) (.conj (.imp (rd_entry0_delta_l ..) (.mem ..))
      (.imp (.mem ..) (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

set_predicate Itb_read_d / itb_read_m (E R Y V x a y b) in M :=
  ⟪a ∈ V → b ∈ Y →
    (rd_entry0_sat_l(x,y,E) ↔ Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    (rd_entry0_sat_l(x,y,R) ↔ a ∈ b) ∧ (rd_entry0_sat_l(x,y,R) → a ∈ Y)⟫

theoremₛ itb_read_delta_l {n} (E R Y V x a y b : Term n) :
    (itb_read_m E R Y V x a y b).IsDelta0 :=
  .imp (.mem ..) (.imp (.mem ..) (.conj (.iff (rd_entry0_delta_l ..) (.atom ..))
    (.conj (.iff (rd_entry0_delta_l ..) (.mem ..)) (.imp (rd_entry0_delta_l ..) (.mem ..)))))

set_predicate Itb_row_d / itb_row_m (α T p E R Y V P Q L H x a y b) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,y) → Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    Itb_value_d(Y,V,P,Q,L,H,x,a) ∧ Itb_order_d(α,T,p,V,x,a,y,b) ∧ Itb_read_d(E,R,Y,V,x,a,y,b)⟫

theoremₛ itb_row_delta_l {n} (α T p E R Y V P Q L H x a y b : Term n) :
    (itb_row_m α T p E R Y V P Q L H x a y b).IsDelta0 :=
  .conj (.imp (.atom ..) (.atom ..)) (.conj (itb_value_delta_l ..)
    (.conj (itb_order_delta_l ..) (itb_read_delta_l ..)))

set_predicate Itb_link_d / itb_link_m (A W α T p E R Y V P Q L H s t) in M :=
  ⟪∀ x ∈ A, ∀ a ∈ W, ∀ y ∈ A, ∀ b ∈ W, kpair0_sat_l(s,x,a) → kpair0_sat_l(t,y,b) →
    Itb_row_d(α,T,p,E,R,Y,V,P,Q,L,H,x,a,y,b)⟫

theoremₛ itb_link_delta_l {n} (A W α T p E R Y V P Q L H s t : Term n) :
    (itb_link_m A W α T p E R Y V P Q L H s t).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (itb_row_delta_l ..))))))

set_predicate Itb_high_d / itb_high_m (A V α p s i) in M :=
  ⟪∃ x ∈ A, ∃ a ∈ V, ∃ j ∈ α, kpair0_sat_l(s,x,a) ∧ rd_entry0_sat_l(x,j,p) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,j) ∨ i ∈ j)⟫

theoremₛ itb_high_delta_l {n} (A V α p s i : Term n) :
    (itb_high_m A V α p s i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.disj (.atom ..) (.mem ..))))))

structure Itb_marks_d (α T A p E R Y P Q L H V W f : M.Domain) : Prop where
  labels : Fn0_d A W f
  onto : ∀ y, M.mem y Y → ∃ x, Rd_entry_d x y f
  cofinal : ∀ i, M.mem i α → ∃ x a j, Rd_entry_d x a f ∧ M.mem a V ∧ Rd_entry_d x j p ∧ (i = j ∨ M.mem i j)
  compare : ∀ ⦃x a y b⦄, Rd_entry_d x a f → Rd_entry_d y b f → Itb_row_d α T p E R Y V P Q L H x a y b

end YesMetaZFC.SetTheory.LargeCardinal
