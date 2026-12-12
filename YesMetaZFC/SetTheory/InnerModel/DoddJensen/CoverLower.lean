import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff

/-! # 完整测度迹的低部幂集

若一个低部子集未在极限层出现，将其见证凝聚为按 κ 加一个端点生成的鼠模型。
这个鼠模型在 K 中为 κ 小。比较后它必须容纳全部测度迹，矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ U V b Y x : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z

theorem Dj_cutoff_d.compare_l (Z : M.Models ZF) {ω κ U V b Y d A W : M.Domain}
    (cut : Dj_cutoff_d (ZF.modelsKP Z) ω κ U V b Y)
    (kd : M.MemberSubset κ d) (small : Dj_small_d (ZF.modelsKP Z) ω κ A)
    (it : Dj_iterable_d (ZF.modelsKP Z) d A W) :
    ∀ x, M.MemberSubset x κ → M.mem x A → M.mem x Y := by
  rcases dj_bounded_subsets_compare_l Z it cut.iterable with inc | rev
  · exact fun x xk => inc x (fun i hi => kd i (xk i hi)) xk
  · obtain_dep ⟨y, yv, na⟩ := cut.escape A small
    have yk := (cut.iterable.stage_l Z).ultra.base.bounds y yv
    exact (na (rev y (fun i hi => kd i (yk i hi)) yk (cut.trace.1 y yv).1)).elim

theorem Dj_cutoff_d.lower_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (cut : Dj_cutoff_d k ω κ U V b Y) (xk : M.MemberSubset x κ) :
    M.mem x Y ↔ Dj_lower_d k x := by
  have ok := (cut.iterable.stage_l Z).ordinal
  constructor
  · intro xy
    obtain_dep ⟨δ, T, W, _, _, kd, _, p, _⟩ := dj_compare_l Z ok cut.iterable cut.iterable
    obtain_dep ⟨d, A, F, m, kd', xa, _⟩ := (p.iterable_l Z cut.iterable).ordinal_subset_mouse_l Z hw kd
      ((p.subsets_l Z xk).mp xy) xk
    exact (dj_lower_ordinal_subset_iff_l Z hw ok xk).mpr (.inr ⟨d, A, F, m, kd', xa⟩)
  · intro low
    obtain_dep ⟨D, B, P, H, it, rank, xb, xh⟩ := (dj_lower_iff_l Z cut.iterable).mp low
    obtain_dep ⟨δ, T, W, _, _, kd, _, p, _⟩ := dj_compare_l Z ok it it
    have xt := (p.low_rank_l Z (.inr rfl) rank x xh).mp xb
    obtain_dep ⟨d, A, F, m, kd', xa, ρ, q, succ, gen⟩ := (p.iterable_l Z it).ordinal_subset_mouse_l Z hw kd xt xk
    obtain_dep ⟨s, code⟩ := pc_triple_exists_l k d A F
    have cs : Dj_mouse_code_d k ω s := ⟨d, A, F, code, m⟩
    obtain ⟨_, ca, cf⟩ := Dj_mouse_construct_d.coordinates_l Z code
    have small := gen.2.2.2.core_small_l C hw ok wk (dj_core_of_single_l Z (.inr ⟨s, cs, ca⟩))
      (dj_core_of_single_l Z (.inr ⟨s, cs, cf⟩)) (KP.successor_isOrdinal k ok succ)
      (fun i hi => ((succ i).mp hi).imp id (Z.1.eq_of_same_members i κ))
    exact cut.compare_l Z ((m.2.1.stage_l Z).ordinal.transitive κ kd') small m.2.1 x xk xa

end YesMetaZFC.SetTheory.InnerModel
