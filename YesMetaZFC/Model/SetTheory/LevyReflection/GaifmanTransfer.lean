import YesMetaZFC.Model.SetTheory.LevyReflection.Arguments

/-! # 共尾有界初等图传递两个反射层之间的相容性
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {r : M.Domain → N.Domain → Prop}
  (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 以关系给出映射，避免为了读取像而在真类上另作选择。 -/
structure Gf_map_d (r : M.Domain → N.Domain → Prop) : Prop where
  total : ∀ x, ∃ y, r x y
  cofinal : ∀ y, ∃ X Y, r X Y ∧ N.mem y Y
  delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ : Env M n, ∀ σ : Env N n,
    (∀ i, r (ρ.bound i) (σ.bound i)) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

theoremₛ lr_all_delta_l {n d} (X : Term d) {φ} (dp : φ.IsDelta0) :
    (lr_all_m n X φ).IsDelta0 := by
  induction n with
  | zero => exact dp
  | succ n ih => exact ih (.forallMem (lr_shift_l n X) dp)

namespace Gf_map_d
variable (map : Gf_map_d (M := M) (N := N) r)
include map

theoremₛ member_l {x y X Y} (xy : r x y) (pair : r X Y) : M.mem x X ↔ N.mem y Y := by
  have mv := map.delta (n := 2) (φ := .mem .newest (.bound 1)) (.mem ..) (by simp [Definitional.Formula.FreeClosed])
    ⟨Fin.cases x (fun _ => X), fun _ => x⟩ ⟨Fin.cases y (fun _ => Y), fun _ => y⟩
    (Fin.cases xy (fun _ => pair))
  simp only [Formula.satisfies_mem_iff] at mv
  exact mv

theoremₛ subset_l {X Y A B} (xa : r X A) (yb : r Y B) : M.MemberSubset X Y ↔ N.MemberSubset A B := by
  have eq := map.delta (n := 2) (φ := Formula.subset .newest (.bound 1)) (.atom ..) (by simp -implicitDefEqProofs)
    ⟨Fin.cases X (fun _ => Y), fun _ => X⟩ ⟨Fin.cases A (fun _ => B), fun _ => A⟩
    (Fin.cases xa (fun _ => yb))
  simp only [Formula.satisfies_subset_iff] at eq
  exact eq

/-- 在 A 中任取参数，未要求参数本身属于图的像。 -/
theoremₛ pair_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed) {X Y A B}
    (xa yb) (sub : M.MemberSubset X Y)
    (low : Lr_step_d (lr_queries_l φ cl) X X) (high : Lr_step_d (lr_queries_l φ cl) Y Y)
    (σ : Env N n) (sa : ∀ i, N.mem (σ.bound i) A) :
    Lr_env_d A σ.free φ σ.bound ↔ Lr_env_d B σ.free φ σ.bound := by
  let w (i : Fin n) : Term (2+n) := .bound ⟨i.val, by omega⟩
  let x := lr_shift_l n (.newest : Term 2)
  let y := lr_shift_l n (.bound 1 : Term 2)
  let p : Formula 1 (2+n) := .iff (lr_rel_m φ x w) (lr_rel_m φ y w)
  have closed : p.FreeClosed := by
    simp only [p, Definitional.Formula.FreeClosed]
    exact ⟨lr_rel_closed_l φ cl x w (by simp [x]) (fun _ => rfl),
      lr_rel_closed_l φ cl y w (by simp [y]) (fun _ => rfl)⟩
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => Y), fun _ => X⟩
  let η : Env N 2 := ⟨Fin.cases A (fun _ => B), σ.free⟩
  have trans := map.delta (φ := lr_all_m n .newest p)
    (lr_all_delta_l _ (.iff (lr_rel_delta_l ..) (lr_rel_delta_l ..)))
    (lr_all_closed_l _ _ _ rfl closed) ρ η (Fin.cases xa (fun _ => yb))
  have here : Formula.satisfies ρ (lr_all_m n .newest p) := by
    apply (lr_all_sat_l n ρ .newest p).mpr
    intro u hu
    let ξ : Env M n := ⟨u, ρ.free⟩
    have val i : (w i).eval (lr_env_l ρ u) = ξ.bound i := lr_env_bound_l ρ u i
    have left := lr_reflect_core_l φ cl low ξ (lr_env_l ρ u) x w (lr_shift_sat_l ρ u .newest) val hu
    have right := lr_reflect_core_l φ cl high ξ (lr_env_l ρ u) y w (lr_shift_sat_l ρ u (.bound 1))
      val (fun i => sub _ (hu i))
    exact (Formula.satisfies_iff_iff ..).mpr (left.symm.trans right)
  have out := (lr_all_sat_l n η .newest p).mp (trans.mp here) σ.bound sa
  have cmp := (Formula.satisfies_iff_iff ..).mp out
  have result := (lr_rel_open_sat_l φ (lr_env_l η σ.bound) w x).symm.trans
    (cmp.trans (lr_rel_open_sat_l φ (lr_env_l η σ.bound) w y))
  have eq : (fun i => (w i).eval (lr_env_l η σ.bound)) = σ.bound := funext (lr_env_bound_l η σ.bound)
  rw [eq, lr_env_free_l, show x.eval (lr_env_l η σ.bound) = A from lr_shift_sat_l η σ.bound .newest,
    show y.eval (lr_env_l η σ.bound) = B from lr_shift_sat_l η σ.bound (.bound 1)] at result
  exact result

end Gf_map_d

end YesMetaZFC.SetTheory
