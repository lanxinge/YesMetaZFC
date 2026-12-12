import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 高共尾度的 Jensen 层对小定义域作收集

先在背景模型中逐点选取见证和出现层。共尾度给出统一的层界后，
有界查询可在原层内重新选取规范见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ F b B X : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Ra_high_d (k : M.Models KP) (κ F b B : M.Domain) : Prop where
  limit : M.IsLimitOrdinal b
  high : Fc_high_d (kp_pair_l k) κ b
  level : Ja_value_d F b B

private set_predicate Ra_entry_level_d / ra_entry_level_m (F x c) in M :=
  ⟪∃ T, Ja_value_d(F,c,T) ∧ x ∈ T⟫

namespace Ra_high_d
variable (ok : M.IsOrdinal κ) (h : Ra_high_d k κ F b B)
include ok h

theorem bound_l (small : M.CardinalLessOrEqual I X κ) (sub : M.MemberSubset X B) :
    ∃ c T, M.mem c b ∧ Ja_value_d F c T ∧ M.MemberSubset X T := by
  let φ : BinarySchema 1 := ⟨closedₛ ra_entry_level_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have sat x c : φ.denote ρ x c ↔ Ra_entry_level_d F x c := readₛ ra_entry_level_sat_l ..
  obtain_dep ⟨f, fn, sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := X) (Y := b) (by
    intro x hx
    exact ((ja_limit_l K h.limit h.level x).mp (sub x hx)).imp fun c q => ⟨q.1, (sat x c).mpr q.2⟩)
  obtain_dep ⟨D, ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have dk := ZF.range_size_l I Z ok small fn ran
  obtain_dep ⟨c, cb, dc⟩ := h.high D
    (fun i hi => ((ran i).mp hi).elim fun _ e => fn.output_mem_of_pairMember e) dk
  obtain_dep ⟨T, lt⟩ := ja_value_exists_l K F c
  refine ⟨c, T, cb, lt, ?_⟩
  intro x hx
  obtain_dep ⟨i, _, xi⟩ := fn.2.2 x hx
  obtain_dep ⟨L, ll, xl⟩ := (sat x i).mp (sel x i xi)
  exact ja_value_mono_l K ((h.limit.1.mem cb).transitive i (dc i ((ran i).mpr ⟨x, xi⟩))) ll lt x xl

theorem collect_l (small : M.CardinalLessOrEqual I X κ) {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y B ∧ φ.denote ρ x y) :
    ∃ T, M.mem T B ∧ M.TransitiveSet T ∧ ∀ x, M.mem x X → ∃ y, M.mem y T ∧ φ.denote ρ x y := by
  obtain_dep ⟨f, fn, sel⟩ := ZFC.uniformize_formula_l I C φ ρ total
  obtain_dep ⟨D, ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have dk := ZF.range_size_l I Z ok small fn ran
  obtain_dep ⟨c, T, cb, lt, dt⟩ := h.bound_l C ok dk
    (fun i hi => ((ran i).mp hi).elim fun _ e => fn.output_mem_of_pairMember e)
  refine ⟨T, ja_value_mem_l K cb lt h.level, ja_value_trans_l K lt, ?_⟩
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
  exact ⟨y, dt y ((ran y).mpr ⟨x, xy⟩), sel x y xy⟩

theorem uniform_l (xb : M.mem X B) (small : M.CardinalLessOrEqual I X κ)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) B)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y B ∧ φ.toBinarySchema.denote ρ y x) :
    ∃ f T, M.mem f B ∧ M.mem T B ∧ Fn0_d X T f ∧
      ∀ x y, Rd_entry_d x y f → φ.toBinarySchema.denote ρ y x := by
  let ψ : BinarySchema n := ⟨closedₛ[binary_pred_closed_l _ _ _ _ (fun _ => rfl) rfl rfl]
    binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)⟩
  have sat x y : ψ.denote ρ x y ↔ φ.toBinarySchema.denote ρ y x := by
    simp only [schema_read, ψ, binary_pred_sat_l]
    rfl
  obtain_dep ⟨T, tb, _, cover⟩ := h.collect_l C ok small ψ ρ (fun x hx =>
    (total x hx).imp fun y hy => ⟨hy.1, (sat x y).mpr hy.2⟩)
  obtain_dep ⟨f, fb, fn, read⟩ := ja_uniform_l Z h.limit.1 h.level xb tb φ ρ par (fun x hx =>
    (cover x hx).imp fun y hy => ⟨hy.1, (sat x y).mp hy.2⟩)
  exact ⟨f, T, fb, tb, fn, read⟩

end Ra_high_d

end YesMetaZFC.SetTheory.InnerModel
