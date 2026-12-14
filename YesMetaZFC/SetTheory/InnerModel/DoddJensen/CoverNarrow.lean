import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeparated
import YesMetaZFC.SetTheory.Card.PowerFunction

/-! # 可数交失败时的两份见证

失败序列必须逃离每个 K 中的 κ 小族。在目标端，平稳分离还迫使
μ 上的可数序列多于 μ。当 μ 是首个不可数基数时，分离族本身可以取为可数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U V : M.Domain} {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

def Dj_count_bound_d (l : M.Models KP) (ω μ : M.Domain) : Prop :=
  ∀ F, M.IsFunctionSpace (kp_pair_l l) F ω μ → M.CardinalLessOrEqual (kp_pair_l l) F μ

/-- 所有无限基数的幂集基数都满足这里的可数闭性。 -/
theoremₛ dj_count_power_l {ν P} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω ν)
    (power : M.IsPowerSetOf P ν) (eq : M.Equinumerous I μ P) : Dj_count_bound_d k ω μ := by
  intro F space
  obtainₛ H, hs := ⟪ω ⟶ P⟫ using I
  obtain_dep ⟨_, bij⟩ := ZF.equinumerous_functionSpace Z I space hs (Structure.Equinumerous.refl Z I ω) eq
  obtain_dep ⟨_, inj⟩ := ZF.power_function_bound_l I Z hw inf inf.2 power hs
  obtain_dep ⟨_, rev⟩ := eq.symm Z I
  obtain_dep ⟨_, fh⟩ := ZF.exists_compositionInjection Z I bij.1 inj
  exact ZF.exists_compositionInjection Z I fh rev.1

structure Dj_escape_d (l : M.Models KP) (ω κ V F : M.Domain) : Prop where
  seq : Fn0_d ω V F
  empty : ¬ ∃ y, M.mem y κ ∧ ∀ i x, Rd_entry_d i x F → M.mem y x
  unbounded : ∀ T, Dj_small_d l ω κ T → ∃ i x, Rd_entry_d i x F ∧ ¬ M.mem x T

theoremₛ Dj_lift_d.escape_l (hw) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (u : Ed_filter_d I j κ κ U) (sq : M.IsCartesianProduct I Q κ κ)
    (agree : Dj_agree_d k ω κ Q A) (wide : Lr_wide_d ω κ)
    (vu : M.MemberSubset V U) (bad : ¬ Dj_cc_d ω κ V) : ∃ F, Dj_escape_d k ω κ V F := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro F fn
  apply Classical.byContradiction
  intro empty
  refine no ⟨F, fn, empty, ?_⟩
  intro T tk
  apply Classical.byContradiction
  intro all
  exact empty (h.family_meet_l Z hw sq agree wide u tk vu fn (fun i x ix =>
    Classical.byContradiction fun miss => all ⟨i, x, ix, miss⟩))

end

open Ideal

/-- 每个成员都在 K 的分离族。族本身没有 K 内的 δ 小覆盖。
最小元可以取在同一个 L 中，L 的每个平稳子集仍可被 K 分裂。 -/
def Dj_separation_d (l : M.Models KP) (ω μ δ : M.Domain) : Prop :=
  ∃ ν T L, (ν = μ ∨ M.mem ν μ) ∧ M.IsInfiniteCardinal (kp_pair_l l) ω ν ∧
    M.IsCofinality (kp_pair_l l) ω ν ∧ M.CardinalLessOrEqual (kp_pair_l l) T ν ∧
    (∀ X, M.mem X T → M.MemberSubset X δ ∧ Dj_core_d l ω X) ∧ Oc_separating_d ω δ L T ∧
    Dj_splitting_d l ω δ L ∧ ∀ Y, M.MemberSubset T Y → ¬ Dj_small_d l ω δ Y

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_separation_d.countable_l (hw : M.IsOmega ω)
    (hμ : M.IsHartogsNumber I μ ω) (sep : Dj_separation_d k ω μ δ) :
    ∃ T L, M.CardinalLessOrEqual I T ω ∧
      (∀ X, M.mem X T → M.MemberSubset X δ ∧ Dj_core_d k ω X) ∧ Oc_separating_d ω δ L T ∧
      Dj_splitting_d k ω δ L ∧ ∀ Y, M.MemberSubset T Y → ¬ Dj_small_d k ω δ Y := by
  obtain_dep ⟨ν, T, L, low, inf, cof, ⟨_, tn⟩, all⟩ := sep
  refine ⟨T, L, ?_, all⟩
  have nm : M.mem ν μ := by
    rcases low with same | lt
    · subst ν
      have reg := ZFC.hartogs_regular_l I C hw
        ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ v => v)⟩ hμ
      have eq := cof.eq reg
      have wm := (hμ.2 ω (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ v => v))
      exact (KP.mem_irrefl_d k μ (eq ▸ wm)).elim
    · exact lt
  obtain_dep ⟨_, nw⟩ := (hμ.2 ν inf.1.1).mp nm
  exact ZF.exists_compositionInjection Z I tn nw

theoremₛ Dj_separation_d.unclosed_l (hd : M.IsHartogsNumber I δ μ)
    (reg : M.IsRegularCardinal I δ) (om : M.IsOrdinal μ)
    (sep) : ¬ Dj_count_bound_d k ω μ := by
  obtain_dep ⟨ν, T, L, low, _, _, sm, _, st, _⟩ := sep
  have tm : M.CardinalLessOrEqual I T μ := by
    rcases low with eq | lt
    · exact eq ▸ sm
    obtain_dep ⟨_, tn⟩ := sm
    obtainₛ _, inc := ⟪ν ↪ μ⟫ using I via (om.transitive ν lt)
    exact ZF.exists_compositionInjection Z I tn inc
  intro closed
  obtainₛ F, space := ⟪ω ⟶ μ⟫ using I
  obtain_dep ⟨_, df⟩ := st.size_l C reg tm space
  obtain_dep ⟨_, fm⟩ := closed F space
  exact hd.not_cardinalLessOrEqual k (ZF.exists_compositionInjection Z I df fm)

end YesMetaZFC.SetTheory.InnerModel
