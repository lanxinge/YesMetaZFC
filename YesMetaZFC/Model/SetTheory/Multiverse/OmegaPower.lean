import YesMetaZFC.Model.Ultrapower
import YesMetaZFC.SetTheory.Filter.Tarski
import YesMetaZFC.Model.FirstOrder.SubstitutionSemantics

/-! # 自然数指标超幂中可数型的实现

在每个指标 i 实现长度不超过 i 的最长可满足前缀。Łoś 定理和尾集的大性
保证选出的单一截面同时满足所有标准位置，允许任意有限组超幂参数。
-/

namespace YesMetaZFC.Logic.FirstOrder.Ultrapower
open Model SetTheory
universe s t r u
variable {σ : Signature.{s,t,r}} (M : Structure.{s,t,r,u} σ)

theorem tail_ultrafilter_l : ∃ U : Filter Nat, U.IsUltrafilter ∧ ∀ k, U.sets (fun i => k ≤ i) := by
  let F : Filter Nat := {
    sets := fun P => ∃ n, ∀ i, n ≤ i → P i
    univ_mem := ⟨0, fun _ _ => trivial⟩
    upward := fun {_ _} ⟨n, h⟩ sub => ⟨n, fun i hi => sub (h i hi)⟩
    inter_mem := fun {_ _} ⟨n, h⟩ ⟨m, g⟩ => ⟨max n m, fun i hi =>
      ⟨h i (Nat.le_trans (Nat.le_max_left ..) hi), g i (Nat.le_trans (Nat.le_max_right ..) hi)⟩⟩ }
  have proper : F.Proper := fun ⟨n, h⟩ => h n (Nat.le_refl n)
  obtain ⟨U, u, ext⟩ := Filter.tarski_filter_extension_l F proper
  exact ⟨U, u, fun k => ext _ ⟨k, fun _ => id⟩⟩

theorem choice_witness_l (U : Filter Nat) : Witness_m M U :=
  ReducedProduct.witness_of_choice_m _ _ (fun _ _ h => Classical.axiomOfChoice h) _

private theorem prefix_large_l (U : Filter Nat) (P : Nat → Nat → Prop) (k : Nat)
    (h : ∀ j < k, U.sets (P j)) : U.sets (fun i => ∀ j < k, P j i) := by
  induction k with
  | zero => exact U.upward U.univ_mem (fun _ _ j hj => False.elim (Nat.not_lt_zero j hj))
  | succ k ih =>
    apply U.upward (U.inter_mem (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k)))
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact hi.1 j lt
    · exact hi.2

theorem sequence_realize_l {U : Filter Nat} (u : U.IsUltrafilter) (tail : ∀ k, U.sets (fun i => k ≤ i))
    {Δ : SortContext σ} {s : σ.SortSymbol} (η : Env (structure_m M U) [] Δ)
    (φ : Nat → OpenFormula σ (s :: Δ))
    (finite : ∀ k, ∃ x, ∀ j < k, (φ j).satisfies (η.pushFree x)) :
    ∃ x, ∀ j, (φ j).satisfies (η.pushFree x) := by
  let F := fun _ : Nat => M
  let ne := nonempty_m (I := Nat) M
  obtain ⟨ρ, rfl⟩ := ReducedProduct.env_surjective_m F U ne η
  let P (j i : Nat) (a : M.Carrier s) :=
    (φ j).satisfies ((ρ.map (ReducedProduct.projection_m F ne i).map).pushFree a)
  let Q (i k : Nat) := ∃ a, ∀ j < k, P j i a
  have los (j) (a : Nat → M.Carrier s) :
      (φ j).satisfies ((ρ.map (ReducedProduct.quotient_m F U ne).map).pushFree (Germ_l.class_l U a)) ↔
        U.sets (fun i => P j i (a i)) := by
    simpa only [Env.map_pushFree] using!
      ReducedProduct.los_m F U ne u (choice_witness_l M U) (φ j) (ρ.pushFree a)
  have large (k) : U.sets (fun i => Q i k) := by
    obtain ⟨x, hx⟩ := finite k
    obtain ⟨a, rfl⟩ := Germ_l.exists_rep_l U x
    apply U.upward (prefix_large_l U (fun j i => P j i (a i)) k (fun j hj => (los j a).mp (hx j hj)))
    exact fun i hi => ⟨a i, hi⟩
  have best (i n : Nat) : ∃ a, ∀ k, k ≤ n → Q i k → ∀ j < k, P j i a := by
    induction n with
    | zero =>
      obtain ⟨a⟩ := M.nonempty s
      exact ⟨a, fun k hk _ j hj => False.elim (by omega)⟩
    | succ n ih =>
      by_cases h : Q i (n+1)
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, fun k hk _ j hj => ha j (Nat.lt_of_lt_of_le hj hk)⟩
      · obtain ⟨a, ha⟩ := ih
        refine ⟨a, fun k hk hq => ha k (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hk ?_)) hq⟩
        exact fun eq => h (by simpa only [eq] using hq)
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i => best i i)
  refine ⟨Germ_l.class_l U a, fun j => (los j a).mpr ?_⟩
  exact U.upward (U.inter_mem (tail (j+1)) (large (j+1)))
    (fun i hi => ha i (j+1) hi.1 hi.2 j (Nat.lt_succ_self j))

end YesMetaZFC.Logic.FirstOrder.Ultrapower
