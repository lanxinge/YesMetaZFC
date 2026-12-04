import YesMetaZFC.Model.SetTheory.Multiverse.Saturation
import YesMetaZFC.Model.SetTheory.Multiverse.OmegaPower
import YesMetaZFC.Model.SetTheory.Countable
import YesMetaZFC.Model.Henkin.StrongCompleteness
import YesMetaZFC.Logic.Arithmetic.Recursive.Universal

/-! # 可数可计算饱和模型的存在性

先在自然数指标的超幂中实现可数型，再取对可计算型见证封闭的可数初等壳。
壳中有限可实现的型在超幂中仍有限可实现，故所登记的见证落回同一个壳。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Logic FirstOrder Automation.SyntaxNatCoding
universe u

/-- 第 e 个可枚举集：某个证书通过第 e 个程序的有限步检查。 -/
def Gh_accept_d (e n : Nat) : Prop := ∃ t k,
  Arithmetic.Recursive.Universal.sim_l k e (Arithmetic.NatPairing.pair_l n t) = 2

theorem gh_accept_index_l {P : Nat → Prop} (h : Arithmetic.Recursive.Ce_d P) :
    ∃ e, ∀ n, P n ↔ Gh_accept_d e n := by
  obtain ⟨f, hf, check⟩ := h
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
  obtain ⟨A, elem, seed, enum, closed⟩ := countable_elementary_with_l M f R
  refine ⟨A, elem, seed, ?_, enum⟩
  intro d η p rec finite
  obtain ⟨i, hi⟩ := gh_accept_index_l rec.1
  have accept (φ : OpenFormula ℒ (.set :: d)) : p φ ↔ Gh_accept_d i (formula_encode pure_symbols_l φ) := by
    refine ⟨fun h => (hi _).mp ⟨φ, h, rfl⟩, fun h => ?_⟩
    obtain ⟨ψ, hp, eq⟩ := (hi _).mpr h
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
  obtain ⟨M, model, _⟩ := Completeness.enumerated_model_m (schedule pure_symbols_l) hc
  obtain ⟨U, u, tail⟩ := Ultrapower.tail_ultrafilter_l
  let P := Ultrapower.structure_m M U
  obtain ⟨a⟩ := P.nonempty .set
  obtain ⟨A, elem, _, sat, enum⟩ := gh_countable_hull_l P (gh_power_saturated_l M u tail) (fun _ => a)
  exact ⟨A.structure_m, (A.models_iff_m elem T).mpr
    ((Ultrapower.models_iff_m M U u (Ultrapower.choice_witness_l M U) T).mpr model), sat, enum⟩

end YesMetaZFC.SetTheory.Multiverse
