import YesMetaZFC.Model.SetTheory.LevyReflection.GaifmanTransfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 由局部反射得到 Gaifman 共尾初等性

将给定参数所在层扩大到容纳目标中的见证。在扩大的层内使用归纳假设，
再把有界真值送回最初的反射层。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {r : M.Domain → N.Domain → Prop}

/-- 任给有限个参数和有限组见证要求，都能在源中找到包含这些参数的
传递集合，并在其中满足全部见证要求。此处不需要源存在幂集。 -/
def Gf_cover_d (M : Structure.{u}) : Prop :=
  ∀ (Φ : Lr_family) {n : Nat} (v : Fin n → M.Domain),
    ∃ X, M.TransitiveSet X ∧ (∀ i, M.mem (v i) X) ∧ Lr_step_d Φ X X

private theoremₛ gf_push_l {n} (σ : Env N n) (y : N.Domain) :
    (σ.push y).bound = Fin.cases y σ.bound := by rowₛ

namespace Gf_map_d
variable (cover : Gf_cover_d M) (map : Gf_map_d (M := M) (N := N) r)
include cover map

private theoremₛ larger_l {X A} (xa : r X A) (Φ : Lr_family) (y) :
    ∃ Y B, r Y B ∧ M.MemberSubset X Y ∧ N.MemberSubset A B ∧ N.mem y B ∧ Lr_step_d Φ Y Y := by
  haveₛ⟨T, U, tu, yu⟩ := map.cofinal y
  haveₛ⟨Y, ty, inside, step⟩ := cover Φ (n := 2) (Fin.cases X (fun _ => T))
  haveₛ⟨B, yb⟩ := map.total Y
  have sub := ty X (inside 0)
  have tb := ty T (inside 1)
  exact ⟨Y, B, yb, sub, (map.subset_l xa yb).mp sub,
    (map.subset_l tu yb).mp tb y yu, step⟩

theoremₛ reflect_with_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed) {X A} (xa)
    (low : Lr_step_d (lr_queries_l φ cl) X X) (σ : Env N n) (par : ∀ i, N.mem (σ.bound i) A) :
    Formula.satisfies σ φ ↔ Lr_env_d A σ.free φ σ.bound := by
  revert cl
  induction φ generalizing X A with
  | falsum | truth => intros; exact Iff.rfl
  | mem s t => intros; exact Iff.rfl
  | atom r hr ts => intros; exact Iff.rfl
  | neg φ ih =>
    intro cl low
    rw [Formula.satisfies_neg_iff, Lr_env_d]
    exact not_congr (ih xa σ par cl low)
  | conj φ ψ ih ih' | disj φ ψ ih ih' | imp φ ψ ih ih' | iff φ ψ ih ih' =>
    intro cl low
    simp only [Definitional.Formula.FreeClosed] at cl
    have left := ih xa σ par cl.1 (fun q hq => low q (List.mem_append_left _ hq))
    have right := ih' xa σ par cl.2 (fun q hq => low q (List.mem_append_right _ hq))
    simp only [Lr_env_d, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, left, right]
  | existsE φ ih =>
    intro cl low
    rw [Formula.satisfies_exists_iff, Lr_env_d]
    constructor
    · rintro ⟨y, hy⟩
      haveₛ⟨Y, B, yb, sub, ab, by', high⟩ := map.larger_l cover xa (lr_queries_l (.existsE φ) cl) y
      haveₛ both := map.pair_l via []
      rw [Lr_env_d, Lr_env_d] at both
      have step := ih yb (σ.push y) (Fin.cases by' (fun i => ab _ (par i))) cl
        (fun q hq => high q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact both.mpr ⟨y, by', step.mp hy⟩
    · rintro ⟨y, ya, hy⟩
      have step := ih xa (σ.push y) (Fin.cases ya par) cl (fun q hq => low q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact ⟨y, step.mpr hy⟩
  | forallE φ ih =>
    intro cl low
    rw [Formula.satisfies_forall_iff, Lr_env_d]
    constructor
    · intro all y ya
      have step := ih xa (σ.push y) (Fin.cases ya par) cl (fun q hq => low q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact step.mp (all y)
    · intro all y
      haveₛ⟨Y, B, yb, sub, ab, by', high⟩ := map.larger_l cover xa (lr_queries_l (.forallE φ) cl) y
      haveₛ both := map.pair_l via []
      rw [Lr_env_d, Lr_env_d] at both
      have step := ih yb (σ.push y) (Fin.cases by' (fun i => ab _ (par i))) cl
        (fun q hq => high q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      balance [step.mpr, both.mp]

/-- 所有见证族在源中有任意高的反射层时，共尾有界初等图保持任意一阶公式。 -/
theoremₛ elementary_with_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env M n) (σ : Env N n) (par : ∀ i, r (ρ.bound i) (σ.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  haveₛ⟨X, _, inside, low⟩ := cover (lr_queries_l φ cl) ρ.bound
  haveₛ⟨A, xa⟩ := map.total X
  let w : Fin n → Term (n+1) := fun i => .bound i.succ
  have left := lr_reflect_core_l φ cl low ρ (ρ.push X) .newest w rfl (fun _ => rfl) inside
  have eq := map.delta (φ := lr_rel_m φ .newest w) (lr_rel_delta_l ..)
    (lr_rel_closed_l φ cl .newest w rfl (fun _ => rfl)) (ρ.push X) (σ.push A) (Fin.cases xa par)
  have right := map.reflect_with_l cover φ cl xa low σ (fun i => (map.member_l (par i) xa).mp (inside i))
  exact left.trans (eq.trans ((lr_rel_open_sat_l φ (σ.push A) w .newest).trans right.symm))

end Gf_map_d

end YesMetaZFC.SetTheory
