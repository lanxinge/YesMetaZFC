import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerSmallMouse
import YesMetaZFC.SetTheory.HereditaryClosure

/-! # 在固定正则基数上比较全部遗传小鼠模型

若比较高度被某只鼠模型取到，它自己就是生成参数。共尾度较低时，
沿一条小共尾集收集生成参数。余下情形得到严格高于全部比较像的极限层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ F b B V H U : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
open Ideal
variable (hw : M.IsOmega ω) (wt : M.mem ω θ)
  (reg : M.IsRegularCardinal I θ) (club : Oc_club_filter_d θ F)

variable (p : M.Models KP) in
private set_predicate Dj_higher_d / dj_higher_m (ω θ F i s) in M using p :=
  ⟪∃ a, Dj_mheight_d(ω,θ,F,s,a) ∧ i ∈ a⟫

include hw in
theoremₛ Dj_mheight_d.small_l {s a} (lim : M.IsLimitOrdinal θ)
    (wt : M.mem ω θ) (hj : H_d I θ H)
    (h : Dj_mheight_d k ω θ F s a) : Hmem_d I θ s ∧ Dj_mouse_code_d k ω s := by
  obtain_dep ⟨_, _, _, ⟨d, X, U, ⟨q, xu, dq⟩, m, ⟨i, it, sz⟩, _⟩, _⟩ := h
  obtain_dep ⟨_, _, lx⟩ := (m.2.1.stage_l Z).level
  have tx := ja_value_trans_l K lx
  have size := ZF.hmem_of_subset_l I Z lim tx (fun _ v => v) it sz
  obtain_dep ⟨T, α, tc, at', sm⟩ := size
  have xT := tc.2.1
  have dT := tc.1 X xT d (m.2.1.stage_l Z).index
  have su := ZF.hmem_of_subset_l I Z lim tx m.2.2.1 it sz
  have sd := ZF.hmem_of_transitive_l I Z tc.1 dT at' sm
  refine ⟨?_, d, X, U, ⟨q, xu, dq⟩, m⟩
  exact (hj s).mp (ZF.h_kpair_limit_l Z hw lim wt hj ((hj d).mpr sd)
    (ZF.h_kpair_limit_l Z hw lim wt hj ((hj X).mpr ⟨T, α, tc, at', sm⟩) ((hj U).mpr su) xu) dq)

include hw wt reg club

private theoremₛ dj_high_keys_l {s} (hs : Hmem_d I θ s ∧ Dj_mouse_code_d k ω s) :
    ∃ v, Dj_mouse_key_d k ω θ F s v := by
  obtain_dep ⟨⟨T, μ, tc, mt, _, inj⟩, d, X, U, code, m⟩ := hs
  obtainₛ _, inc := ⟪X ↪ T⟫ using I via (tc.1 X (rd_triple_mem_l code tc.1 tc.2.1).2.1)
  have size := ZF.exists_compositionInjection Z I inc inj
  obtain_dep ⟨a, ρ, q, data⟩ := m.regular_key_l C hw wt reg mt size club
  obtain_dep ⟨v, tag⟩ := pc_triple_exists_l k a ρ q
  exact ⟨v, d, X, U, code, m, ⟨μ, mt, size⟩, a, ρ, q, tag, data⟩

theoremₛ dj_height_alternative_l :
    (∃ A, Hmem_d I θ A ∧ ∀ s, Hmem_d I θ s → Dj_mouse_code_d k ω s → Dj_mouse_construct_d A s) ∨
    ∃ b B V, Dj_strict_d k ω θ F b ∧ ∀ κ, M.mem κ θ → Dj_high_level_d k κ θ F b B V := by
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtainₛ U, sep := ⟪s ∈ H | Dj_mouse_code_d(ω, s)⟫
  have read s : M.mem s U ↔ Hmem_d I θ s ∧ Dj_mouse_code_d k ω s :=
    (sep s).trans (and_congr (hh s) Iff.rfl)
  by_cases ne : ∃ s, M.mem s U
  case neg =>
    exact .inl ⟨ω, (hh ω).mp (ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wt),
      fun s sm m => (ne ⟨s, (read s).mpr ⟨sm, m⟩⟩).elim⟩
  obtain_dep ⟨b, B, V, ob, lb, cut, it, heights, above, _⟩ :=
    dj_family_at_l C hw ⟨wt, reg, club⟩ (fun s h => dj_high_keys_l C hw wt reg club ((read s).mp h)) ne
  by_cases max : ∃ s, M.mem s U ∧ Dj_mheight_d k ω θ F s b
  · obtain_dep ⟨s, su, sb⟩ := max
    refine .inl ⟨s, ((read s).mp su).1, fun t tm mouse => ?_⟩
    obtain_dep ⟨a, ta, low⟩ := heights t ((read t).mpr ⟨tm, mouse⟩)
    exact Classical.byContradiction fun miss => KP.mem_irrefl_d k b (low b (sb.strict_l Z hw ta miss))
  have strict : Dj_strict_d k ω θ F b := by
    intro s a sa
    have su := (read s).mpr (sa.small_l C hw reg.isLimitOrdinal wt hh)
    obtain_dep ⟨d, sd, db⟩ := heights s su
    obtain rfl := sd.unique_l Z sa
    rcases KP.ordinal_trichotomy_l k (sd.level_l Z).1 ob with eq | lt | gt
    · exact (max ⟨s, su, eq ▸ sd⟩).elim
    · exact lt
    · exact (KP.mem_irrefl_d k b (db b gt)).elim
  by_cases high : ∀ κ, M.mem κ θ → Fc_high_d I κ b
  · have lim : M.IsLimitOrdinal b := by
      refine ⟨ob, Classical.byContradiction fun empty =>
        ja_zero_l K (fun i hi => empty ⟨i, hi⟩) lb θ (it.stage_l Z).index, fun i ib => ?_⟩
      obtain_dep ⟨_, a, _, sa, ia⟩ := above i ib
      exact ⟨a, strict sa, ia⟩
    exact .inr ⟨b, B, V, strict, fun κ kt => ⟨⟨lim, high κ kt, lb⟩, cut, it⟩⟩
  have fail : ∃ κ, M.mem κ θ ∧ ¬ Fc_high_d I κ b := Classical.byContradiction fun no =>
    high (fun κ kt => Classical.byContradiction fun miss => no ⟨κ, kt, miss⟩)
  obtain_dep ⟨κ, kt, low⟩ := fail
  have bad : ∃ D, M.MemberSubset D b ∧ M.CardinalLessOrEqual I D κ ∧
      ¬ ∃ i, M.mem i b ∧ M.MemberSubset D i := by
    apply Classical.byContradiction
    intro no
    exact low (fun D db sm => Classical.byContradiction fun miss => no ⟨D, db, sm, miss⟩)
  obtain_dep ⟨D, db, small, un⟩ := bad
  let ψ : BinarySchema 3 := {code := closedₛ dj_higher_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨fun i => [ω,θ,F].get i, fun _ => θ⟩
  have sat i s : ψ.denote ρ i s ↔ Dj_higher_d k ω θ F i s := readₛ dj_higher_sat_l k ..
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l I C ψ ρ (X := D) (Y := U) (by
    intro i id'
    obtain_dep ⟨s, a, su, sa, ia⟩ := above i (db i id')
    exact ⟨s, su, (sat i s).mpr ⟨a, sa, ia⟩⟩)
  obtainₛ A, ran := ⟪ranₛ(f)⟫
  have size := ZF.range_size_l I Z (reg.isCardinal.1.mem kt) small fn ran
  have sub : M.MemberSubset A H := fun s sa => ((ran s).mp sa).elim fun _ is' =>
    (hh s).mpr ((read s).mp (fn.output_mem_of_pairMember is')).1
  refine .inl ⟨A, (hh A).mp (ZFC.h_small_closed_l I C hw reg wt hh sub kt size), fun t tm mouse => ?_⟩
  obtain_dep ⟨a, ta, _⟩ := heights t ((read t).mpr ⟨tm, mouse⟩)
  apply Classical.byContradiction
  intro miss
  refine un ⟨a, strict ta, fun i id' => ?_⟩
  obtain_dep ⟨s, _, is'⟩ := fn.2.2 i id'
  obtain_dep ⟨d, sd, ld⟩ := (sat i s).mp (pick i s is')
  have sa := (dj_mouse_construct_self_l Z A).transitive_l Z ((ran s).mpr ⟨i, is'⟩)
  exact (ta.level_l Z).1.transitive d (sd.strict_l Z hw ta (fun st => miss (sa.mono_l Z st))) i ld

end YesMetaZFC.SetTheory.InnerModel
