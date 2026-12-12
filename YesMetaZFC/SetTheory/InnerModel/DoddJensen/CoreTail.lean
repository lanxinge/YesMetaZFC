import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerEnumeration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSeedChoice

/-! # 稳定迭代对低部与鼠模型的同时控制

在源层编码生成的相对类内，按任意给定的正则基数重建最大层。
低部成员由遗传大小判定。生成鼠模型则先比较到该层，再从参数壳恢复原编码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z
local_alias "I" => kp_pair_l k

namespace Dj_club_tail_d
variable {ω κ F b B W s T : M.Domain} (hw : M.IsOmega ω) (tail : Dj_club_tail_d k ω κ F b B W)
    (code : Rd_triple_d s κ B W) (tc : Tc_d s T)
include tail code tc

private theorem level_l {δ P : M.Domain} (kd : M.mem κ δ) (reg : M.IsRegularCardinal I δ)
    (club : Oc_club_filter_d δ P) :
    ∃ a Y U, Dj_club_top_d k δ P a Y U ∧ Relative.La_d T Y ∧ Relative.La_d T U := by
  obtain_dep ⟨a, Y, U, move, top⟩ := tail.higher δ P kd reg club
  obtain ⟨kt, bt, wt⟩ := rd_triple_mem_l code tc.1 tc.2.1
  have known {x} (hx : M.mem x T) :=
    Relative.la_transitive_l T K₀ tc.1 (Relative.la_seed_l T K₀) hx
  have it := tail.top.2.2.2.1
  have inside := Relative.la_measure_iterate_l z tc.1 (known kt) (known bt) (known wt) (it.stage_l z) it move
  exact ⟨a, Y, U, top, inside.2⟩

include hw

theorem lower_l {x : M.Domain} (hx : Dj_lower_d k x) : Relative.La_d T x := by
  obtain_dep ⟨δ, H, P, kd, wd, reg, hh, club, xh⟩ := dj_club_above_l Z hw tail.regular.isCardinal.1 x
  obtain_dep ⟨_, Y, _, top, yt, _⟩ := tail.level_l Z code tc kd reg club
  exact Relative.la_transitive_l T K₀ tc.1 yt ((top.hereditary_l Z hw wd reg club ((hh x).mp xh)).mpr hx)

theorem mouse_l {t : M.Domain} (m : Dj_mouse_code_d k ω t) : Relative.La_d T t := by
  obtain_dep ⟨A, one⟩ := KP.exists_singleton k t
  obtain_dep ⟨δ, P, kd, ⟨_, reg, club⟩, keys⟩ := dj_family_comparison_l Z hw tail.regular.isCardinal.1
    (C := A) (fun u hu => ((one u).mp hu).symm ▸ m)
  obtain_dep ⟨_, D, X, V, tx, mouse, _, a, ρ, q, _, key⟩ := keys t ((one t).mpr rfl)
  obtain_dep ⟨c, C, S, ⟨oc, lc, cut, _, max⟩, ct, st⟩ := tail.level_l Z code tc kd reg club
  have ac : M.MemberSubset a c := by
    obtain_dep ⟨oa, _, _, _, α, L, Q, G, K, H, _, _, Y, U, e, R, _, suc, rec, _, _, at', _, cy, ly⟩ := key
    have move : Dj_iterate_d k D X V δ δ Y U := ⟨α, L, Q, G, K, H, e, R, suc, rec, at'⟩
    exact max a ⟨oa, Y, U, move.iterable_l z mouse.2.1, cy, ly, move.stage_l.index⟩
  balance [key.recover_l z hw mouse.2.2.1, tc.1]

theorem core_l {x : M.Domain} (hx : Dj_constructible_d k ω x) : Relative.La_d T x := by
  rcases hx with hl | ⟨t, m, U, hu, xu⟩
  · exact Relative.la_of_l_l z tc.1 hl
  · exact Relative.la_seed_mono_l z tc.1 (Relative.la_tc_l z tc.1 (tail.mouse_l Z hw code tc m) hu) xu

end Dj_club_tail_d

/-- 两个分支的包含关系均由真实模型和实际迭代给出。 -/
theorem dj_lower_core_alternative_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ((dj_lower_model_l z).Models ZFC ∧ ∀ x, Dj_lower_d k x → Dj_constructible_d k ω x) ∨
    ∃ κ F b B W s T, Dj_club_tail_d k ω κ F b B W ∧ Rd_triple_d s κ B W ∧ Tc_d s T ∧
      (Relative.la_model_l T K₀).Models ZFC ∧
      (∀ x, Dj_lower_d k x → Relative.La_d T x) ∧ (∀ x, Dj_constructible_d k ω x → Relative.La_d T x) := by
  rcases dj_lower_zfc_or_tail_l Z hw with base | ⟨κ, F, b, B, W, tail⟩
  · exact .inl ⟨base, fun _ => dj_lower_generated_l z hw base⟩
  · obtain_dep ⟨s, code⟩ := pc_triple_exists_l k κ B W
    obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I z s
    obtain ⟨_, _, cut, it, _⟩ := tail.top
    have base := (it.stage_l z).la_zfc_l z (fun x hx => (cut.1 x hx).1) code tc
    exact .inr ⟨κ, F, b, B, W, s, T, tail, code, tc, base, fun _ => tail.lower_l Z hw code tc,
      fun _ => tail.core_l Z hw code tc⟩

end YesMetaZFC.SetTheory.InnerModel
