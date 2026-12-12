import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySize
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClubTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubLevels
import YesMetaZFC.SetTheory.Hereditary

/-! # 遗传小对象的统一比较临界点

把对象的传递闭包和一个秩界同时放进小壳，再迭代到给定的正则基数。
到达该基数时，所有层都从同一个 club 滤子读取谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 小载体的实际可迭代前鼠模型在指定正则基数处以同一个 club 滤子为谓词。 -/
theorem Dj_iterable_d.regular_iterate_l (Z : M.Models ZFC) {ω μ κ D X U F : M.Domain}
    (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (wκ : M.mem ω κ) (μκ : M.mem μ κ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) X μ)
    (club : Oc_club_filter_d κ F) (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ Y W, Dj_iterate_d k D X U κ κ Y W ∧ Dj_iterable_d k κ Y W ∧ Ra_cut_d F Y W ∧ Ra_level_d F Y := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have lim := ZF.infiniteCardinal_isLimitOrdinal z I hw (ZF.omega_cardinal_l I z hw)
    ⟨reg.isCardinal, ZF.exists_inclusionInjection z I (reg.isCardinal.1.transitive ω wκ)⟩
  obtain_dep ⟨α, L, Q, G, K, V, sa, hist, row⟩ := it.regular_fixed_l Z hw wκ reg μκ small
  have h := (dj_history0_iff_l k).mp hist
  obtain_dep ⟨Y, W, c, R, sy⟩ := h.at_index_l row
  have move : Dj_iterate_d k D X U κ κ Y W := ⟨α, L, Q, G, K, V, c, R, sa, hist, sy⟩
  exact ⟨Y, W, move, move.iterable_l z it, move.club_level_l z hw wκ reg lim club⟩

/-- κ 预先固定。每个遗传大小小于 κ 的低部对象都能在 κ 上找到实际的 club 层。 -/
theorem dj_lower_club_l (Z : M.Models ZFC) {ω κ F D X U x : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) (p : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U)
    (hx : Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ x) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    Dj_lower_d k x ↔ ∃ a, Dj_club_wit_d k κ F x a := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l z
  have oκ := reg.isCardinal.1
  obtain_dep ⟨T, ν, tc, νκ, small⟩ := hx
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l I z oκ
  have xv := ZF.rk_transitive_bound_l I z tc.1 reg.isCardinal νκ small rank x tc.2.1
  constructor
  · intro low
    obtain_dep ⟨r, H, rκ, hr, xh⟩ := (ZF.v_limit_mem_l I z rank reg.isLimitOrdinal.2.2 x).mp xv
    have or' := oκ.mem rκ
    obtain_dep ⟨a, A, N, E, it, hE, xA, xE⟩ := (dj_lower_iff_l z p).mp low
    obtain_dep ⟨δ, B, P, _, _, rδ, _, t, _, _⟩ := dj_compare_l z or' it it
    have bt := t.stage_l
    obtain_dep ⟨_, _, lev⟩ := bt.level
    have trB := ja_value_trans_l K lev
    have xB := (t.low_rank_l z (.inr rfl) hE x xE).mp xA
    -- T ∪ (r+1) 是传递种子，既固定 x，也让坍塌后的临界点仍越过其秩界。
    obtain_dep ⟨s, os, rs⟩ := KP.ordinal_successor_l k or'
    obtain_dep ⟨J, un⟩ := KP.exists_unionOfTwo k T s
    have tr : M.TransitiveSet J := fun y hy a ay => (un a).mpr
      (((un y).mp hy).imp (fun yt => tc.1 y yt a ay) (fun ys => os.transitive y ys a ay))
    have sub : M.MemberSubset J B := fun y hy => ((un y).mp hy).elim (tc.2.2 B trB xB y)
      (fun ys => trB δ bt.index y ((rs y).mp ys |>.elim (bt.ordinal.transitive r rδ y)
        (fun eq => (z.1.eq_of_same_members y r eq).symm ▸ rδ)))
    obtain_dep ⟨μ, μκ, inf, νμ, rμ⟩ := ZF.common_cardinal_l I z oκ wκ νκ rκ
    obtain_dep ⟨_, h₁⟩ := small
    obtain_dep ⟨_, h₂⟩ := νμ
    have sμ := ZF.infinite_insert_l I z hw inf rμ (a := r) (S := s)
      (fun y => (rs y).trans (or_congr Iff.rfl ⟨z.1.eq_of_same_members y r, fun e => e ▸ fun _ => Iff.rfl⟩))
    have jμ := ZF.infinite_union_two_l I z hw inf (ZF.exists_compositionInjection z I h₁ h₂) sμ un
    obtain_dep ⟨d, C, W, S, it', cμ, hS, jc, vs⟩ := (t.iterable_l z it).lower_hull_l Z hw inf tr sub jμ
      ((un r).mpr (.inr rs.predecessor_mem)) rδ hr
    obtain_dep ⟨Y, U', move, itY, cut, level⟩ := it'.regular_iterate_l Z hw reg wκ μκ cμ club
    have hY := (move.low_rank_l z (.inr rfl) hS x (vs x xh)).mp (jc x ((un x).mpr (.inl tc.2.1)))
    obtain_dep ⟨b, ob, hy⟩ := level
    exact ⟨b, ob, Y, U', itY, cut, hy, hY⟩
  · rintro ⟨_, _, Y, W, q, _, _, xY⟩
    exact .inr ⟨κ, Y, W, V, q, rank, xY, xv⟩

end YesMetaZFC.SetTheory.InnerModel
