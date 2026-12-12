import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 成员满嵌入下的实际传递坍塌 -/

namespace YesMetaZFC.SetTheory
open InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem Mc_iso_d.source_ext_l (k : M.Models KP) {H X F : M.Domain} (h : Mc_iso_d H X F)
    (tr : M.TransitiveSet X) : Mc_ext_d H := by
  intro a ha b hb same
  obtain_dep ⟨x, hx, ax⟩ := h.function.2.1 a ha
  obtain_dep ⟨y, hy, by'⟩ := h.function.2.1 b hb
  have eq : x = y := mc_transitive_ext_l k.1 tr x hx y hy (fun z hz => by
    obtain_dep ⟨p, pz⟩ := h.onto z hz
    exact (h.member p a z x pz ax).symm.trans
      ((same p (h.function.bound_l pz).1).trans (h.member p b z y pz by')))
  exact h.injective a b x ax (eq.symm ▸ by')

theorem Mc_map_d.image_l (k : M.Models KP) (l : N.Models KP) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {H X F : M.Domain} (h : Mc_map_d H X F) : Mc_map_d (e H) (e X) (e F) := by
  have f := fn0_function_l k h.function
  have read {a b : N.Domain} (ab : Rd_entry_d a b (e F)) := (image_entries_l e full f.1.1 a b).mp ab
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  refine ⟨fn0_of_function_l l (KP.kp_function_from_to_image_l k l e ei full f), ?_, ?_⟩
  · intro y hy
    obtain_dep ⟨x, hx, rfl⟩ := (full X y).mp hy
    obtain_dep ⟨a, ax⟩ := h.onto x hx
    exact ⟨e a, KP.kp_edge_image_l k l e ei full ax⟩
  · intro a b x y ax by'
    obtain_dep ⟨a₀, x₀, ax₀, rfl, rfl⟩ := read ax
    obtain_dep ⟨b₀, y₀, by₀, rfl, rfl⟩ := read by'
    exact mem.trans ((h.member a₀ b₀ x₀ y₀ ax₀ by₀).trans mem.symm)

end YesMetaZFC.SetTheory
