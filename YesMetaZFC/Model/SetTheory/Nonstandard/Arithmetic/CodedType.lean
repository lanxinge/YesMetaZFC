import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Spill
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction

/-! # 内部公式族的标准部分同时可实现 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Model.Nonstandard.Cut
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule ct_sat := sc_sat_formula_l

set_predicate Ct_prefix_d / ct_prefix_m (ω c E G d) in M using I :=
  ⟪∃ f ∈ E, ∀ i ∈ d, ∀ a, st_entry(i, a, G) → ct_sat(ω, c, a, f)⟫

/-- 每个标准前缀可满足时，在任一非标准界以下仍有一个可满足的非标准前缀。 -/
theoremₛ ct_prefix_spill_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω c E G} (hw : M.IsOmega ω)
    (h : ∀ d, Std_d d → Ct_prefix_d I ω c E G d) :
    Coi_d mem_lt_l (fun d : {x // M.mem x ω} => Std_d d.val) (fun d => Ct_prefix_d I ω c E G d.val) := by
  intro b nb
  have hn : ¬ Omega_std_d ω := fun hω => nb (hω b.val b.property)
  obtainₛ s, hd := ⟪d ∈ ω | Ct_prefix_d(ω, c, E, G, d)⟫ via sep using I
  refine (std_spill_of_sep_l K hw hn ⟨s, hd⟩).mp ?_ b nb
  intro d ⟨k, hk⟩
  obtain_dep ⟨e, hs, he⟩ := hw.1.2 d.val d.property
  have st : Std_d e := ⟨k + 1, d.val, hk, hs⟩
  exact ⟨⟨e, he⟩, st, hs.predecessor_mem, h e st⟩

/-- 对实际编码的公式族，一个允许的赋值同时实现全部标准位置。 -/
theoremₛ ct_realize_std_l (K sep)
    .. (hw)
    (hn : ¬ Omega_std_d ω) (h) :
    ∃ f, M.mem f E ∧ ∀ i, Std_d i → ∀ a, M.PairMember I i a G → Sc_sat_d I ω c a f := by
  obtain ⟨b, nb⟩ := omega_nonstd_l hn
  obtain_dep ⟨d, nd, _, f, hf, hs⟩ := ct_prefix_spill_l I K sep hw h b nb
  exact ⟨f, hf, fun i hi => hs i (ns_above_l K hw d.property nd hi)⟩

end YesMetaZFC.SetTheory.Internal
