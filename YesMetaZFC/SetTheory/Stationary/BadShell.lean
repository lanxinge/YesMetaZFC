import YesMetaZFC.SetTheory.Stationary.CountableWindow
import YesMetaZFC.SetTheory.Stationary.CountableTargetEnd
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 坏壳的实际集合定义

坏壳是不具有可数初等捕获端延伸的可数初等子结构。保护层用实际 Vβ 表达，
并要求端延伸等式的右侧是旧壳的整个 Vκ 迹；不以任意小集合替代秩初段。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule bh_mem := smem_sat_l
set_predicate_rule bh_sub := ssub_sat_l
set_predicate_rule bh_elementary := selem_sat_l
set_predicate_rule bh_rank_level := v_sat_l

set_predicate Bh_elem_d / bh_elem_m (ω U Z) in M using I :=
  ⟪∃ c R d S, bh_mem(c, U, R) ∧ bh_sub(c, d, U, R, Z, S) ∧ bh_elementary(ω, c, d)⟫

theoremₛ Bh_elem_d.subset_l {ω U Z} (h : Bh_elem_d I ω U Z) : M.MemberSubset Z U := by
  obtain_dep ⟨_,_,_,_,_,sub,_⟩ := h
  exact sub.subset

set_predicate Bh_extension_d / bh_extension_m (ω κ K U E Z) in M using I :=
  ⟪∃ Y, Bh_elem_d(ω, U, Y) ∧ st_card_le(Y, ω) ∧ Z ⊆ Y ∧ Ch_capture_d(E, Y) ∧
    ∃ β P, β ∈ κ ∧ bh_rank_level(β, P) ∧ Ch_end_d(K, P, Z, Y)⟫

set_predicate Bh_bad_d / bh_bad_m (ω κ K U E Z) in M using I :=
  ⟪Bh_elem_d(ω, U, Z) ∧ st_card_le(Z, ω) ∧ κ ∈ Z ∧ E ∈ Z ∧ ¬ Bh_extension_d(ω, κ, K, U, E, Z)⟫

set_predicate Bh_badset_d / bh_badset_m (ω κ K U E A) in M using I :=
  ⟪∀ Z, Z ∈ A ↔ Bh_bad_d(ω, κ, K, U, E, Z)⟫

/-- 坏壳族由真实幂集分离构造，并非待调用者提供的未知集合。 -/
theoremₛ bh_badset_exists_l (hZF : M.Models ZF) (ω κ K U E : M.Domain) :
    ∃ A, Bh_badset_d I ω κ K U E A := by
  obtainₛ P, power := ⟪𝒫(U)⟫
  obtainₛ A, sep := ⟪Z ∈ P | Bh_bad_d(ω, κ, K, U, E, Z)⟫ using I
  refine ⟨A,fun Z => (sep Z).trans ?_⟩
  exact ⟨And.right,fun h => ⟨(power Z).mpr (h.1.subset_l I),h⟩⟩

/-- 整个坏壳集合的秩界只需载体位于极限窗口。 -/
theoremₛ Bh_badset_d.rank_l (hZF) {ω κ K U E A ℓ V}
    (bad : Bh_badset_d I ω κ K U E A) (limit : M.IsLimitOrdinal ℓ) (rank : V_d I ℓ V)
    (hU : M.mem U V) : M.mem A V := by
  obtainₛ P, power := ⟪𝒫(U)⟫
  exact v_subset_mem_l I rank (v_power_mem_l I rank limit hU power)
    (fun Z hZ => (power Z).mpr (((bad Z).mp hZ).1.subset_l I))

end YesMetaZFC.SetTheory.Stationary
