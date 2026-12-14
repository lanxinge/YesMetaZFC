import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSeedChoice
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute

/-! # 核心模型的秩切片和最小生成元

对固定秩段的每个元素取最小生成鼠模型。若这些生成元都可由一个鼠模型构造，
则它的相对构造类能直接算出核心模型的整个秩切片。否则所得集合严格共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_least_d / dj_least_m (ω x s) in M using k, k.1 :=
  ⟪Dj_mouse_code_d(ω,s) ∧ Dj_mouse_construct_d(s,x) ∧
    ∀ t, Dj_mouse_code_d(ω,t) → Dj_mouse_construct_d(t,x) →
      Formula.satisfies_extensionalEq_iff_eq(s,t) ∨ Dj_mouse_lt_d(ω,s,t)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ dj_generator_rank_cut_l {r V} (s : M.Domain) (rank : V_d I r V) :
    ∃ D, Dj_mouse_construct_d s D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ Dj_mouse_construct_d s x := by
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z s
  have read x : Relative.La_d T x ↔ Dj_mouse_construct_d s x := by
    refine ⟨fun hx => ⟨T, tc, hx⟩, ?_⟩
    rintro ⟨U, uc, xu⟩
    exact tc_unique_l Z.1 uc tc ▸ xu
  obtain_dep ⟨D, hd, cut⟩ := rc_rank_cut_l Z (P := Relative.La_d T)
    (fun _ => Relative.la_ordinal_l T K₀ tc.1) (fun hx => Relative.la_transitive_l T K₀ tc.1 hx)
    (Relative.la_model_zf_l T Z tc.1) rank
  exact ⟨D, (read D).mp hd, fun x => (cut x).trans (and_congr Iff.rfl (read x))⟩

end

variable (C : M.Models ZFC) {ω : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z
local_alias "I" => kp_pair_l k

/-- 收集一个秩段所需的最小生成元。所得集合中的每个元素确实是某个对象的最小生成元。 -/
theoremₛ dj_least_family_l (hw : M.IsOmega ω) (V : M.Domain) (mice : ∃ s, Dj_mouse_code_d k ω s) :
    ∃ A, (∀ s, M.mem s A → ∃ x, M.mem x V ∧ Dj_least_d k ω x s) ∧
      ∀ x, M.mem x V → Dj_constructible_d k ω x → ∃ s, M.mem s A ∧ Dj_least_d k ω x s := by
  obtainₛ D, read := ⟪x ∈ V | Dj_constructible_d(ω, x)⟫
  obtainₛ B, cover := ⟪∀ x ∈ D, ∃ s ∈ B, Dj_least_d(ω, x, s)⟫
  case total =>
    intro x hx
    have existsGen : ∃ t, Dj_mouse_code_d k ω t ∧ Dj_mouse_construct_d t x := by
      rcases ((read x).mp hx).2 with hl | ht
      · exact mice.imp fun _ h => ⟨h, dj_mouse_construct_of_l_l z hl⟩
      · exact ht
    exact dj_generator_least_l C hw existsGen
  obtainₛ A, cut := ⟪s ∈ B | ∃ x ∈ V, Dj_least_d(ω, x, s)⟫
  refine ⟨A, fun s hs => ((cut s).mp hs).2, fun x xv hx => ?_⟩
  obtain_dep ⟨s, sb, hs⟩ := cover x ((read x).mpr ⟨xv, hx⟩)
  have h := hs
  exact ⟨s, (cut s).mpr ⟨sb, ⟨x, xv, h⟩⟩, h⟩

end YesMetaZFC.SetTheory.InnerModel
