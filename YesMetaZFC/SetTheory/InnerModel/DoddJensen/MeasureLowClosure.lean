import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyBound

/-! # 迭代箭头保持初段对低子集和短函数的封闭性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {c X A R d Y B S j κ δ P Q : M.Domain} (k : M.Models KP)
local_alias "I" => kp_pair_l k

/-- 取反例存在式，一次反射层中所有取值的有界条件。 -/
theoremₛ Spred_s1map_d.forall_l (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (rep : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    (∀ x, M.mem x X → φ.denote ρ x) ↔ ∀ x, M.mem x Y → φ.denote η x := by
  let q : Formula 1 (n+1) := .neg φ.code.erase
  let p : Formula 1 n := .existsE (pr_base_m q)
  have dq : q.IsDelta0 := .neg φ.delta0
  have cp : p.FreeClosed := pr_base_closed_l q φ.code.closed
  have read {c X A R : M.Domain} (s : Spred_d I c X A R) (tr : M.TransitiveSet X)
      (v : Env M n) (inside : ∀ i, M.mem (v.bound i) X) (x : {z // M.mem z X}) :
      let u : Env (smdl_structure_l I (R := R) s.1.2.1) n := ⟨fun i => ⟨v.bound i, inside i⟩, fun _ => x⟩
      ¬ Formula.satisfies u p ↔ ∀ z, M.mem z X → φ.denote v z := by
    intro u
    have sat (z : {t // M.mem t X}) : Formula.satisfies (u.push z) (pr_base_m q) ↔ ¬ φ.denote v z.val := by
      rw [pr_base_sat_l I k s tr _ _ dq, Formula.satisfies_neg_iff, UnarySchema.denote_iff]
      exact not_congr (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun h z hz => Classical.byContradiction fun no => h ⟨⟨z, hz⟩, (sat ⟨z, hz⟩).mpr no⟩,
      fun h ⟨z, hz⟩ => (sat z).mp hz (h z.val z.property)⟩
  obtain_dep ⟨x, hx⟩ := sx.1.2.1
  obtain_dep ⟨y, hy⟩ := sy.1.2.1
  refine (read sx tx ρ (fun i => f.inject.1.input_mem_of_pairMember (rep i)) ⟨x, hx⟩).symm.trans
    (Iff.trans ?_
      (read sy ty η (fun i => f.inject.1.output_mem_of_pairMember (rep i)) ⟨y, hy⟩))
  apply not_congr
  refine f.source p cp (.existsE (.bounded (.pure dq))) _ _ ?_
  exact rep

def Dj_low_closed_d (κ P X : M.Domain) : Prop :=
  ∀ x, M.mem x X → (M.MemberSubset x κ ∨ Fn0_d κ P x) → M.mem x P

theoremₛ Spred_s1map_d.low_closed_l (sx sy f tx ty)
    (pq : Rd_entry_d P Q j) (ab : Rd_entry_d κ δ j) :
    Dj_low_closed_d κ P X ↔ Dj_low_closed_d δ Q Y := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .imp (.disj (Formula.subset .newest (.bound 2))
      (fn0_m (.bound 2) (.bound 1) .newest)) (.mem .newest (.bound 1))
    delta0 := deltaₛ .imp (.disj (.atom ..) (fn0_delta_l ..)) (.mem ..) }
  let ρ (P κ : M.Domain) : Env M 2 := ⟨Fin.cases P (fun _ => κ), fun _ => P⟩
  have sat X P κ : Dj_low_closed_d κ P X ↔ ∀ x, M.mem x X → φ.denote (ρ P κ) x := by
    simp only [schema_read, φ, Formula.satisfies_imp_iff, Formula.satisfies_disj_iff, fn0_sat_l k.1,
      Formula.satisfies_subset_iff, Formula.satisfies_mem_iff]
    rfl
  exact (sat X P κ).trans ((f.forall_l k sx sy tx ty φ (ρ P κ) (ρ Q δ)
    (Fin.cases pq (fun _ => ab))).trans (sat Y Q δ).symm)

end YesMetaZFC.SetTheory.InnerModel
