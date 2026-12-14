import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation

/-! # 扩张代表中的有界选择
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 对任意外部有界公式，真值的指标集在底层，见证在同一代表族中统一选取。 -/
structure Dj_choice_d (κ X G : M.Domain) : Prop where
  trace : ∀ {n} (h : Fin n → M.Domain), (∀ r, M.mem (h r) G) → ∀ {φ : Formula 1 n},
    φ.IsDelta0 → φ.FreeClosed → ∃ S, M.mem S X ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ Dj_point_d h φ i
  select : ∀ {n} (h : Fin n → M.Domain), (∀ r, M.mem (h r) G) → ∀ (t : Term n), t.freeSupport = [] →
    ∀ {φ : Formula 1 (n+1)}, φ.IsDelta0 → φ.FreeClosed → ∃ g, M.mem g G ∧ ∀ i, M.mem i κ →
      Dj_point_d h (Formula.existsMem t φ) i →
        Dj_point_d (Fin.cases g h) (.conj (.mem .newest t.weaken) φ) i

theoremₛ Dj_present_d.choice_l {γ ε L P}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (pres : Dj_present_d k ω γ L P ε Y V j A) (pool : Dj_pool_d k ω κ A G)
    (full : ∀ S, M.MemberSubset S κ → Dj_core_d k ω S → M.mem S X) :
    Dj_choice_d κ X G := by
  obtain ⟨s, lev, cy, cv, _, ran⟩ := pres.base_l Z
  have fn := (s.inject_l Z).1
  have sub : M.MemberSubset A Y := fun y ya => ((ran y).mp ya).elim fun _ xy => fn.output_mem_of_pairMember xy
  constructor
  · intro n h hg φ d c
    obtain_dep ⟨S, cs, read⟩ := pool.trace_l Z hw ok cy sub h hg d c
    exact ⟨S, full S (fun i hi => ((read i).mp hi).1) cs, read⟩
  intro n h hg t ht φ d c
  let θ : Delta0UnarySchema n := {
    code := closedₛ[by exact ⟨⟨rfl, (Definitional.Term.freeSupport_weaken _).trans ht⟩, c⟩]
      .conj (.mem .newest t.weaken) φ
    delta0 := deltaₛ .conj (.mem ..) d }
  have ec := (Formula.existsMem_freeClosed t φ).mpr ⟨ht, c⟩
  obtain_dep ⟨S, cs, read⟩ := pool.trace_l Z hw ok cy sub h hg (.existsMem t d) ec
  have sk : M.MemberSubset S κ := fun i hi => ((read i).mp hi).1
  obtain_dep ⟨g, gg, sel⟩ := s.select_l Z hw lev cy cv ok ran pool h hg cs sk θ (by
    intro i is' x y iy xy
    let ρ : Env M n := ⟨x, fun _ => i⟩
    let η : Env M n := ⟨y, fun _ => i⟩
    have ysat : Formula.satisfies η (Formula.existsMem t φ) :=
      (dj_point_env_l (fun r => ((pool _).mp (hg r)).1) (sk i is') y iy _).mp ((read i).mp is').2
    have xsat := (s.delta_l Z (.existsMem t d) ec ρ η xy).mpr ysat
    obtain_dep ⟨u, ut, val⟩ := (Formula.satisfies_existsMem_iff ..).mp xsat
    have tl : M.mem (t.eval ρ) L := by
      cases t with
      | bound l => exact fn.input_mem_of_pairMember (xy l)
      | free l => cases ht
    obtain_dep ⟨_, _, lx⟩ := s.level
    refine ⟨u, ja_value_trans_l K lx _ tl u ut, ?_⟩
    simp only [θ, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
    exact ⟨ut, val⟩)
  refine ⟨g, gg, fun i ik hi => ?_⟩
  simpa only [θ, Definitional.ClosedFormula.erase_of_open] using sel i ((read i).mpr ⟨ik, hi⟩)

end YesMetaZFC.SetTheory.InnerModel
