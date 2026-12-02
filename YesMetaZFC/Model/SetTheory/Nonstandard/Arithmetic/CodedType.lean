import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction

/-! # 内部公式族的标准部分同时可实现 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule ct_sat := sc_sat_formula_l

set_predicate Ct_prefix_d / ct_prefix_m (ω c E G d) in M using I :=
  ⟪∃ f ∈ E, ∀ i ∈ d, ∀ a, st_entry(i, a, G) → ct_sat(ω, c, a, f)⟫

/-- 对实际编码的公式族，若每个标准前缀有允许的赋值，一个赋值便实现全部标准位置。 -/
theorem ct_realize_std_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω c E G : M.Domain} (hw : M.IsOmega ω)
    (hn : ¬ Omega_std_d ω) (h : ∀ d, Std_d d → Ct_prefix_d I ω c E G d) :
    ∃ f, M.mem f E ∧ ∀ i, Std_d i → ∀ a, M.PairMember I i a G → Sc_sat_d I ω c a f := by
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push c).push E).push G
  let P : UnarySchema 4 := {
    code := closedₛ[ct_prefix_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl]
      ct_prefix_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain ⟨s, hs⟩ := sep P ρ ω
  have hd (d : M.Domain) : M.mem d s ↔ M.mem d ω ∧ Ct_prefix_d I ω c E G d := by
    apply (hs d).trans
    rw [UnarySchema.denote_iff]
    refine and_congr_right (fun _ => ?_)
    have e := ct_prefix_sat_l I K.1 (ρ.push d) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    change _ ↔ Ct_prefix_d I ω c E G d at e
    simpa only [P, Definitional.ClosedFormula.erase_of_open] using e
  obtain ⟨d, ds, dn⟩ := std_overspill_l K.1 hw hn (fun x hx => (hd x).mpr
    ⟨by obtain ⟨_, hx⟩ := hx; exact num_mem_l K.1 hw hx, h x hx⟩)
  obtain ⟨dw, f, hf, hsat⟩ := (hd d).mp ds
  exact ⟨f, hf, fun i hi => hsat i (ns_above_l K hw dw dn hi)⟩

end YesMetaZFC.SetTheory.Internal
