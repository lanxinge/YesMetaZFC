import YesMetaZFC.Model.Ultrapower
import YesMetaZFC.SetTheory.Filter.Tarski
import YesMetaZFC.Model.FirstOrder.SubstitutionSemantics
import YesMetaZFC.Model.SetTheory.Multiverse.Saturation
import YesMetaZFC.Model.SetTheory.Countable
import YesMetaZFC.Model.Henkin.StrongCompleteness
import YesMetaZFC.Logic.Arithmetic.Recursive.Universal

section _merged_0_OmegaPower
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
  obtain_dep ⟨U, u, ext⟩ := Filter.tarski_filter_extension_l F proper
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
end _merged_0_OmegaPower

section _merged_1_SaturatedModels
/-! # 可数可计算饱和模型的存在性

先在自然数指标的超幂中实现可数型，再取对可计算型见证封闭的可数初等壳。
壳中有限可实现的型在超幂中仍有限可实现，故所登记的见证落回同一个壳。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Logic FirstOrder Automation.SyntaxNatCoding
universe u

/-- 第 e 个可枚举集：某个证书通过第 e 个程序的有限步检查。 -/
noncomputable def Gh_accept_d (e n : Nat) : Prop := ∃ t k,
  Arithmetic.Recursive.Universal.sim_l k e (Arithmetic.NatPairing.pair_l n t) = 2

theorem gh_accept_index_l {P : Nat → Prop} (h : Arithmetic.Recursive.Ce_d P) :
    ∃ e, ∀ n, P n ↔ Gh_accept_d e n := by
  obtain_dep ⟨f, hf, check⟩ := h
  obtain ⟨c, rfl⟩ := Arithmetic.PrimitiveRecursive.complete_m hf
  refine ⟨Arithmetic.Recursive.Universal.index_l c, fun n => (check n).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, hit⟩
    obtain ⟨k, hk⟩ := Arithmetic.Recursive.Universal.complete_m c (Arithmetic.NatPairing.pair_l n t)
    exact ⟨t, k, by rw [hk k (Nat.le_refl k), hit]⟩
  · rintro ⟨t, k, hit⟩
    have h := Arithmetic.Recursive.Universal.sound_m k c _ (by rw [hit]; decide)
    rw [hit] at h
    exact ⟨t, by omega⟩

/-- 自然数尾集超滤给出的超幂已经实现任意可数的一元型。 -/
theorem gh_power_saturated_l (M : FirstOrder.Structure.{0,0,0,u} ℒ) {U : Filter Nat}
    (ultra : U.IsUltrafilter) (tail : ∀ k, U.sets (fun i => k ≤ i)) :
    Mv_saturated_d (Ultrapower.structure_m M U) := by
  intro Δ η p _ finite
  by_cases ne : ∃ φ, p φ
  · obtain ⟨φ, hφ⟩ := ne
    let coding : Completeness.Henkin.NatCoding {φ // p φ} :=
      ⟨fun t => formula_encode pure_symbols_l t.val, fun _ _ h => Subtype.ext (formula_encode_injective _ h)⟩
    obtain ⟨e, onto⟩ := enum_exists_l coding ⟨φ, hφ⟩
    have part (k : Nat) : ∃ x, ∀ j < k, (e j).val.satisfies (η.pushFree x) := by
      obtain ⟨x, hx⟩ := finite ((List.range k).map (fun j => (e j).val))
        (fun _ h => (List.mem_map.mp h).elim fun j h => h.2 ▸ (e j).property)
      exact ⟨x, fun j hj => hx _ (List.mem_map_of_mem (List.mem_range.mpr hj))⟩
    obtain ⟨x, hx⟩ := Ultrapower.sequence_realize_l M ultra tail η (fun j => (e j).val) part
    refine ⟨x, fun ψ hψ => ?_⟩
    obtain ⟨j, hj⟩ := onto ⟨ψ, hψ⟩
    have eq : (e j).val = ψ := congrArg Subtype.val hj
    exact eq ▸ hx j
  · obtain ⟨x⟩ := (Ultrapower.structure_m M U).nonempty .set
    exact ⟨x, fun φ h => (ne ⟨φ, h⟩).elim⟩

/-- 给定任意可数个指定元素，在饱和模型内取得包含它们的可数可计算饱和初等子模型。 -/
theorem gh_countable_hull_l (M : FirstOrder.Structure.{0,0,0,u} ℒ) (sat : Mv_saturated_d M) (f : Nat → M.Carrier .set) :
    ∃ A : Substructure_m M, A.Elementary_m ∧ (∀ n, A.carrier .set (f n)) ∧
      Mv_saturated_d A.structure_m ∧ ∃ e : Nat → A.structure_m.Carrier .set, Function.Surjective e := by
  let R : Hull_requests_d M := fun i d η a => ∀ φ : OpenFormula ℒ (.set :: d),
    Gh_accept_d i (formula_encode pure_symbols_l φ) → φ.satisfies (η.pushFree a)
  obtain_dep ⟨A, elem, seed, enum, closed⟩ := countable_elementary_with_l M f R
  refine ⟨A, elem, seed, ?_, enum⟩
  intro d η p rec finite
  obtain ⟨i, hi⟩ := gh_accept_index_l rec.1
  have accept (φ : OpenFormula ℒ (.set :: d)) : p φ ↔ Gh_accept_d i (formula_encode pure_symbols_l φ) := by
    refine ⟨fun h => (hi _).mp ⟨φ, h, rfl⟩, fun h => ?_⟩
    obtain_dep ⟨ψ, hp, eq⟩ := (hi _).mpr h
    exact (formula_encode_injective _ eq) ▸ hp
  let ν := η.map A.incl_m.map
  have read (φ : OpenFormula ℒ (.set :: d)) (a : A.structure_m.Carrier .set) :
      φ.satisfies (η.pushFree a) ↔ φ.satisfies (ν.pushFree a.val) := by
    exact (elem φ (η.pushFree a)).trans (Iff.of_eq (congrArg (fun ρ => φ.satisfies ρ)
      (Logic.FirstOrder.Env.map_pushFree A.incl_m.map η a)))
  obtain ⟨x, hx⟩ := sat d ν p rec (fun l hl => (finite l hl).elim fun a ha =>
    ⟨a.val, fun φ hφ => (read φ a).mp (ha φ hφ)⟩)
  obtain ⟨a, ha⟩ := closed i d η ⟨x, fun φ hφ => hx φ ((accept φ).mpr hφ)⟩
  exact ⟨a, fun φ hp => (read φ a).mpr (ha φ ((accept φ).mp hp))⟩

/-- 每个一致的纯隶属理论都有可数可计算饱和模型。取 T 为纯 ZFC 即得复宇宙的非空性所需模型。 -/
theorem gh_ccsm_exists_l (T : Theory ℒ) (hc : Derives.Consistent T (free := []) []) :
    ∃ M : FirstOrder.Structure.{0,0,0,0} ℒ, Mv_ccsm_d T M := by
  obtain_dep ⟨M, model, _⟩ := Completeness.enumerated_model_m (schedule pure_symbols_l) hc
  obtain_dep ⟨U, u, tail⟩ := Ultrapower.tail_ultrafilter_l
  let P := Ultrapower.structure_m M U
  obtain ⟨a⟩ := P.nonempty .set
  obtain_dep ⟨A, elem, _, sat, enum⟩ := gh_countable_hull_l P (gh_power_saturated_l M u tail) (fun _ => a)
  exact ⟨A.structure_m, (A.models_iff_m elem T).mpr
    ((Ultrapower.models_iff_m M U u (Ultrapower.choice_witness_l M U) T).mpr model), sat, enum⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_SaturatedModels
