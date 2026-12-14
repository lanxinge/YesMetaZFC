import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreTail

/-! # 共同临界点以下的鼠模型计数

把比较像的层号、固定的生成界及有限参数像放进最大 club 层的紧邻后继。
同一比较阶段的三元组能恢复源鼠模型，因此这给出集合编码的单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ F b B W : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z

/-- 比较层不一定严格低于最大层，故须在后继层中同时容纳层号本身。 -/
theoremₛ Dj_club_top_d.key_mem_l {a Y t v}
    (top : Dj_club_top_d k κ F b B W) (oa : M.IsOrdinal a) (ba : M.mem b a)
    (ly : Ja_value_d F a Y) (key : Dj_mouse_key_d k ω κ F t v) : M.mem v Y := by
  obtain_dep ⟨D, X, U, _, m, _, c, ρ, q, tuple, data⟩ := key
  obtain_dep ⟨oc, _, _, p, α, L, Q, G, K, H, o, f, T, P, e, R, std, suc, rec, zero, ij, at', pq, cut, lt⟩ := data
  have move : Dj_iterate_d k D X U κ κ T P := ⟨α, L, Q, G, K, H, e, R, suc, rec, at'⟩
  have it := move.iterable_l Z m.2.1
  have cb := top.2.2.2.2 c ⟨oc, T, P, it, cut, lt, move.stage_l.index⟩
  have ca := ordinal_down_l k oc oa cb ba
  have cy := ja_value_ordinals_l K₀ oa ly c ca
  have ty := ja_value_mono_l K₀ (oa.transitive c ca) lt ly
  have hist := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨_, _, root⟩ := hist.root_at_l ⟨κ, suc.predecessor_mem⟩ zero
  have fn := hist.arrow_function_l ij root at'
  have rr := hist.fixed_l Z ij root.1 std.1.1
  exact (ja_value_closed_l K₀ oa ly).1 .triple c ρ q cy (ty ρ (fn.output_mem_of_pairMember rr))
    (ty q (fn.output_mem_of_pairMember pq)) v (rd_triple_value_l Z.1 tuple)

end

variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

theoremₛ Dj_club_top_d.small_mice_l {A} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (club : Oc_club_filter_d κ F)
    (top : Dj_club_top_d k κ F b B W)
    (fam : ∀ t, M.mem t A → Hmem_d I κ t ∧ Dj_mouse_code_d k ω t) : M.CardinalLessOrEqual I A κ := by
  obtain_dep ⟨a, Y, bs, oa, ly, _, inj⟩ := top.successor_bound_l C hw wk reg club
  have keys t (ta : M.mem t A) : ∃ v, Dj_mouse_key_d k ω κ F t v := by
    obtain_dep ⟨⟨T, μ, tc, mk, _, size⟩, D, X, U, tx, mouse⟩ := fam t ta
    have xt := (rd_triple_mem_l tx tc.1 tc.2.1).2.1
    obtainₛ _, inc := ⟪X ↪ T⟫ using I via (tc.1 X xt)
    have small := ZF.exists_compositionInjection z I inc size
    obtain_dep ⟨c, ρ, q, data⟩ := mouse.regular_key_l C hw wk reg mk small club
    obtain_dep ⟨v, tuple⟩ := pc_triple_exists_l k c ρ q
    exact ⟨v, D, X, U, tx, mouse, ⟨μ, mk, small⟩, c, ρ, q, tuple, data⟩
  obtainₛ g, fn, edge := ⟪t ∈ A ↦ v ∈ Y | Dj_mouse_key_d(ω, κ, F, t, v)⟫ using I
  case unique => exact fun t _ u v hu hv => hu.unique_l z hv
  case bound => exact fun t v _ h => top.key_mem_l z oa bs.predecessor_mem ly h
  have j : M.IsSetInjectionFromTo I g A Y := by
    refine ⟨fn, ?_⟩
    intro s t v e₁ e₂
    obtain ⟨_, hs⟩ := (edge s v).mp e₁
    obtain ⟨_, ht⟩ := (edge t v).mp e₂
    exact hs.injective_l z hw ht
  balance [ZF.exists_compositionInjection z]

/-- 对每个正则不可数 κ，或者遗传小鼠模型至多有 κ 个，或者 κ 在 J[F] 中可测。 -/
theoremₛ dj_mice_bound_or_measurable_l (hw wk reg club) :
    let N := ja_model_l z F
    (∃ A, M.CardinalLessOrEqual I A κ ∧ ∀ t, M.mem t A ↔ Hmem_d I κ t ∧ Dj_mouse_code_d k ω t) ∨
    (N.Models ZFC ∧ (∀ a, M.IsOrdinal a → ∃ x : N.Domain, x.val = a) ∧
      ∃ d : N.Domain, d.val = κ ∧ Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l z F))) d) := by
  classical
  intro N
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I z reg.isCardinal
  obtainₛ A, sep := ⟪t ∈ H | Dj_mouse_code_d(ω, t)⟫
  have read t : M.mem t A ↔ Hmem_d I κ t ∧ Dj_mouse_code_d k ω t :=
    (sep t).trans (and_congr (hh t) Iff.rfl)
  by_cases ne : ∃ t, M.mem t A
  · obtain_dep ⟨t, ta⟩ := ne
    obtain_dep ⟨D, X, U, _, m⟩ := ((read t).mp ta).2
    rcases dj_club_top_or_measurable_l C hw wk reg club m.2.1 with ⟨_, _, _, top⟩ | meas
    · exact .inl ⟨A, top.small_mice_l C hw wk reg club (fun t => (read t).mp), read⟩
    · exact .inr meas
  · exact .inl ⟨A, ZF.exists_inclusionInjection z I (fun t ht => (ne ⟨t, ht⟩).elim), read⟩

end YesMetaZFC.SetTheory.InnerModel
