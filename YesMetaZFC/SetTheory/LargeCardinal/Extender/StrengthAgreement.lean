import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawExactHistory
import YesMetaZFC.SetTheory.LargeCardinal.Extender.WordIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.MeasureLength
open scoped YesMetaZFC.Tactic.Slim

/-! # 从序数子集覆盖得到支撑以下的有限幂一致性

先在目标中编号有限幂，再把该编号沿已有的反向一致性送回源。源子集的
编号像是一个较小序数的子集；强度覆盖搬运此像，原单射随后恢复同一个子集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 一项序列空间的坐标恰好回收字母表；目标源不必预先拥有 κ。 -/
theoremₛ Ea_subset_d.alphabet_l {ω κ K X R μ J Y S}
    (subsets : Ea_subset_d ω κ X Y) (source : Ep_source_d I ω κ K X R)
    (target : Ep_source_d I ω μ J Y S) (ho : M.IsOrdinal κ) : ∃ K', Ep_source_d I ω κ K' Y S := by
  haveₛ⟨z, _, hz⟩ := source.omega.1.1
  haveₛ⟨o, os, hot⟩ := source.omega.1.2 z hz
  haveₛ⟨D, hD, ds⟩ := source.space_l hZF hot
  have hDY := subsets o D D hot ds (fun _ h => h) hD
  obtainₛ c from target.code
  have hκY : M.mem κ Y := target.coordinates_l hZF hDY
    (fun t i a ht ia => (((ds t).mp ht).bound_l ia).2) (fun a ha => by
      obtainₛ f, fn, values := ⟪o ↦ a⟫ using I via ha
      exact ⟨f,z,(ds f).mpr (fn0_of_function_l (ZF.modelsKP hZF) fn),hz,
        (values z a).mpr ⟨os.predecessor_mem,rfl⟩⟩)
  exact target.rebase_l hκY source.below
    (sc_ordinal_small_l hZF target.omega target.transitive hc target.theory hκY ho)

/-- 目标中的实际有限幂编号与反向包含把序数子集覆盖升级为有限幂覆盖。 -/
theoremₛ ea_subset_cover_l {ω κ K X R K' Y S}
    (source) (target : Ep_source_d I ω κ K' Y S) (ho)
    (cover : ∀ A, M.mem A X → M.MemberSubset A κ → M.mem A Y)
    (back : Ea_subset_d ω κ Y X) : Ea_subset_d ω κ X Y := by
  obtainₛ c from source.code
  obtainₛ d from target.code
  intro n D A hn space sub hA
  haveₛ hD := target.space_mem_l via []
  haveₛ⟨e, he, ei⟩ := target.finite_index_l hZF ho
  have index := (fillₛ Sc_index_d.of_injection_l .. ho ei).mono_l
    (fun f hf => ((target.finite_l (ZF.modelsKP hZF)) f).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP hZF) ((space f).mp hf)⟩)
  haveₛ⟨g, hg, gi⟩ := index.restrict_l hZF target.omega target.transitive hd target.theory hD target.cardinal_mem he
  haveₛ hgX := back.function_l via [fn0_of_function_l (ZF.modelsKP hZF) gi.1]
  let ρ := envₛ[g, A]
  let φ : UnarySchema 2 := { code := closedₛ set! (y R z) ⟪∃ x ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫ }
  have read y : φ.denote ρ y ↔ ∃ a, M.mem a A ∧ Rd_entry_d a y g := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hZF.1]; rfl
  haveₛ⟨C, hC, cs⟩ := sc_separate_source_l I hZF source.omega source.transitive hc source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..)) ρ (by rowₛ) source.cardinal_mem
  have hCY := cover C hC (fun y hy => ((cs y).mp hy).1)
  let η := envₛ[g, C]
  let ψ : UnarySchema 2 := { code := closedₛ set! (x R z) ⟪∃ y ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫ }
  have decode a : ψ.denote η a ↔ ∃ y, M.mem y C ∧ Rd_entry_d a y g := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hZF.1]; rfl
  haveₛ⟨B, hB, bs⟩ := sc_separate_source_l I hZF target.omega target.transitive hd target.theory ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (rd_entry0_delta_l ..)) η (by rowₛ) hD
  have eq := hZF.1.eq_of_same_members B A (fun a => by
    rw [bs a, decode a]
    constructor
    · rintro ⟨_, y, hy, hay⟩
      haveₛ⟨b, hb, hby⟩ := (read y).mp ((cs y).mp hy).2
      balance [gi.2]
    · intro ha
      chaseₛ)
  exact eq ▸ hB

theoremₛ Es_strength_d.agree_l {ω L K X R K' Y S}
    (source : Ep_source_d I ω L K X R) (target : Ep_source_d I ω L K' Y S)
    (ho : M.IsOrdinal L) (hωL : M.mem ω L) (back : Ea_subset_d ω L Y X)
    (strength : Es_strength_d X L Y) : ∀ μ, M.mem μ L → Ea_agree_d ω μ X Y := by
  haveₛ⟨c, mx⟩ := source.code
  haveₛ⟨d, my⟩ := target.code
  have forward ν (hν : M.mem ν L) (hw : M.MemberSubset ω ν) : Ea_subset_d ω ν X Y := by
    have sub := ho.transitive ν hν
    obtain ⟨K₀, sx⟩ := source.rebase_l (source.transitive L source.cardinal_mem ν hν) hw (source.cardinal_small.mono_mem_l I mx (source.transitive L source.cardinal_mem ν hν) sub)
    obtain ⟨K₁, sy⟩ := target.rebase_l (target.transitive L target.cardinal_mem ν hν) hw (target.cardinal_small.mono_mem_l I my (target.transitive L target.cardinal_mem ν hν) sub)
    exact ea_subset_cover_l hZF sx sy (ho.mem hν) (fun A hA => strength.1 ν hν A hA) (back.mono_l hZF sub)
  intro μ hμ
  have up : Ea_subset_d ω μ X Y := by
    rcases (ho.mem hμ).trichotomy hZF.1 (source.omega.isOrdinal (ZF.modelsKP hZF)) (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) μ ω) with eq | lt | gt
    · exact (hZF.1.eq_of_same_members μ ω eq).symm ▸ forward ω hωL (fun _ h => h)
    · exact (forward ω hωL (fun _ h => h)).mono_l hZF (source.omega.transitive (ZF.modelsKP hZF) μ lt)
    · exact forward μ hμ ((ho.mem hμ).transitive ω gt)
  exact fun n D A hn hd sub => ⟨up n D A hn hd sub, (back.mono_l hZF (ho.transitive μ hμ)) n D A hn hd sub⟩

end YesMetaZFC.SetTheory.LargeCardinal
