import YesMetaZFC.SetTheory.InnerModel.Order.LocalSuccessor
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 有序状态的总坐标读取

正常输入读取 Kuratowski 对的坐标；非对输入返回空集。因此递归算子在所有集合
输入上都有定义，而真实递归历史的值仍由原配对图验证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) (i : Bool) in
set_predicate Rp_coord_d / rp_coord_m (p x y) in M using hE :=
  ⟪if i then kpair0_sat_l(p, y, x) else kpair0_sat_l(p, x, y)⟫

@[simp] theorem rp_coord_closed_l {n} (i : Bool) (p x y : Term n)
    (hp : p.freeSupport = []) (hx : x.freeSupport = []) (hy : y.freeSupport = []) : (rp_coord_m i p x y).FreeClosed := by
  cases i <;> simp -implicitDefEqProofs [rp_coord_m, hp, hx, hy]
theorem rp_coord_delta_l {n} (i : Bool) (p x y : Term n) : (rp_coord_m i p x y).IsDelta0 := by
  cases i <;> exact kpair0_delta_l ..

noncomputable def Rp_proj_d (i : Bool) (p x : M.Domain) : Prop :=
  (∃ y, Rp_coord_d i p x y) ∨ (¬ Ri_valid_d p ∧ ∀ z, ¬ M.mem z x)
variable (hE : Extensional M) (i : Bool) in
set_predicate Rp_proj_bounds_d / rp_proj_m (p x) in M using hE satisfies rp_proj_read_l :=
  ⟪(∃ s ∈ p, ∃ y ∈ s, Rp_coord_d[i] (p, x, y)) ∨
    (¬ ri_valid_sat_l(p) ∧ (∀ z ∈ x, ⊥))⟫

theorem rp_proj_delta_l {n} (i : Bool) (p x : Term n) : (rp_proj_m i p x).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (rp_coord_delta_l ..))) (.conj (.neg (ri_valid_delta_l _)) (.forallMem _ .falsum))
theorem rp_proj_sat_l (hE : Extensional M) {n} (ρ : Env M n) (i : Bool) (p x : Term n) :
    Formula.satisfies ρ (rp_proj_m i p x) ↔ Rp_proj_d i (p.eval ρ) (x.eval ρ) := by
  rw [rp_proj_read_l hE i, Rp_proj_bounds_d, Rp_proj_d]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨_, _, y, _, h⟩; exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    have hy : ∃ s, M.mem s (p.eval ρ) ∧ M.mem y s := by
      cases i
      · exact (kpair_union_l M h y).mpr (Or.inr rfl)
      · exact (kpair_union_l M h y).mpr (Or.inl rfl)
    obtain_dep ⟨s, hs, hy⟩ := hy
    exact ⟨s, hs, y, hy, h⟩

noncomputable def rp_proj_s (i : Bool) : Delta0BinarySchema 0 where
  code := closedₛ[by simp -implicitDefEqProofs] rp_proj_m i (.bound 1) .newest
  delta0 := deltaₛ rp_proj_delta_l ..
theorem rp_proj_schema_l (hE : Extensional M) (ρ : Env M 0) (i : Bool) (p x : M.Domain) :
    (rp_proj_s i).toBinarySchema.denote ρ p x ↔ Rp_proj_d i p x := by
  simp only [schema_read, rp_proj_s]
  exact rp_proj_sat_l hE _ _ _ _

theorem rp_proj_total_l (hKP : M.Models KP) (i : Bool) (p : M.Domain) : ∃ x, Rp_proj_d i p x := by
  classical
  by_cases hp : Ri_valid_d p
  · obtain_dep ⟨a, b, hp⟩ := hp
    cases i
    · exact ⟨a, Or.inl ⟨b, hp⟩⟩
    · exact ⟨b, Or.inl ⟨a, hp⟩⟩
  · obtain ⟨E, he⟩ := KP.exists_empty hKP; exact ⟨E, Or.inr ⟨hp, he⟩⟩

theorem rp_proj_unique_l (hE : Extensional M) {i p x y} (h : Rp_proj_d (M := M) i p x) (g : Rp_proj_d i p y) : x = y := by
  have valid {x y} (h : Rp_coord_d i p x y) : Ri_valid_d p := by
    cases i
    · exact ⟨x, y, h⟩
    · exact ⟨y, x, h⟩
  rcases h with ⟨a, h⟩ | ⟨hp, hx⟩ <;> rcases g with ⟨b, g⟩ | ⟨hp', hy⟩
  · cases i
    · exact (kpair_injective_l M h g).1
    · exact (kpair_injective_l M h g).2
  · exact (hp' (valid h)).elim
  · exact (hp (valid g)).elim
  · exact hE.eq_of_same_members x y (fun z => iff_of_false (hx z) (hy z))

theorem rp_proj_pair_l (hE : Extensional M) {p U R x : M.Domain} (hp : KPair_d M p U R) (i : Bool) :
    Rp_proj_d i p x ↔ x = if i then R else U := by
  have hx : Rp_proj_d i p (if i then R else U) := by cases i <;> exact Or.inl ⟨_, hp⟩
  exact ⟨fun h => rp_proj_unique_l hE h hx, fun h => h ▸ hx⟩

end YesMetaZFC.SetTheory.InnerModel
