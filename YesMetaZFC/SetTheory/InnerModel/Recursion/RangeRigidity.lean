import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.Tactic.Witness.Standard

/-! # 传递源上的成员嵌入由值域决定

取映到同一点而彼此不同的原像对，令第一坐标对成员关系极小。
两边的每个成员都有相同的像，从而两个原像必须相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {j₀ L' P₀ f' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}

theoremₛ Fn0_d.range_rigidity_l (k : M.Models KP)
    (tx : M.TransitiveSet X) (tu : M.TransitiveSet U) (f : Fn0_d X Y j) (g : Fn0_d U Y h)
    (left : ∀ ⦃x y a b⦄, Rd_entry_d x a j → Rd_entry_d y b j → (M.mem x y ↔ M.mem a b))
    (right : ∀ ⦃x y a b⦄, Rd_entry_d x a h → Rd_entry_d y b h → (M.mem x y ↔ M.mem a b))
    (same : ∀ a, (∃ x, Rd_entry_d x a j) ↔ ∃ y, Rd_entry_d y a h) :
    X = U ∧ j = h := by
  obtainₛ D,read := ⟪x ∈ X | ∃ y ∈ U, ∃ a ∈ Y, rd_entry0_sat_l(x,a,j) ∧ rd_entry0_sat_l(y,a,h) ∧ x ≠ y⟫ via₀ k
  have bad {x y a} (xa : Rd_entry_d x a j) (ya : Rd_entry_d y a h) (diff : x ≠ y) :=
    (read x).mpr ⟨(f.bound_l xa).1,y,(g.bound_l ya).1,a,(f.bound_l xa).2,xa,ya,diff⟩
  have agree {x y a} (xa : Rd_entry_d x a j) (ya : Rd_entry_d y a h) : x = y := by
    apply Classical.byContradiction
    intro diff
    obtain_dep ⟨u,ud,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨x,bad xa ya diff⟩
    obtain_dep ⟨ux,v,vu,b,_,ub,vb,ne⟩ := (read u).mp ud
    apply ne
    apply k.1.eq_of_same_members u v
    intro t
    constructor
    · intro tU
      obtain_dep ⟨c,_,tc⟩ := f.2.1 _ (tx _ ux _ tU)
      obtain_dep ⟨s,sc⟩ := (same c).mp ⟨t,tc⟩
      have eq : t = s := Classical.byContradiction fun no => min t (bad tc sc no) tU
      exact eq.symm ▸ (right sc vb).mpr ((left tc ub).mp tU)
    · intro tv
      obtain_dep ⟨c,_,tc⟩ := g.2.1 _ (tu _ vu _ tv)
      obtain_dep ⟨s,sc⟩ := (same c).mpr ⟨t,tc⟩
      have su := (left sc ub).mpr ((right tc vb).mp tv)
      have eq : s = t := Classical.byContradiction fun no => min s (bad sc tc no) su
      exact eq ▸ su
  have point x (xx : M.mem x X) : ∃ a, Rd_entry_d x a j ∧ Rd_entry_d x a h := by
    obtain_dep ⟨a,_,xa⟩ := f.2.1 _ xx
    obtain_dep ⟨y,ya⟩ := (same a).mp ⟨x,xa⟩
    exact ⟨a,xa,(agree xa ya).symm ▸ ya⟩
  have eq : X = U := by
    apply k.1.eq_of_same_members X U
    intro x
    refine ⟨fun xx => (point x xx).elim fun _ e => (g.bound_l e.2).1,?_⟩
    intro xu
    obtain_dep ⟨a,_,xa⟩ := g.2.1 _ xu
    obtain_dep ⟨y,ya⟩ := (same a).mpr ⟨x,xa⟩
    exact agree ya xa ▸ (f.bound_l ya).1
  exact ⟨eq,f.ext_l k.1 (eq.symm ▸ g) point⟩

end YesMetaZFC.SetTheory.InnerModel
