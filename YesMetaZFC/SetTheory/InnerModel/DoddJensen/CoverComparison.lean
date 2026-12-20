import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverReduction

/-! # 先后选取的反例壳及其交换三角形

第二个壳可同时捕获任意给定的小集和前一张图。两边用同一个目标
鼠模型集和同一个目标遗传片段，中间箭头保留原滤子与内部初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)

structure Dj_transition_d (l : M.Models KP) (ω κ ν η ξ B j N p S G E H U f : M.Domain) : Prop
    extends Dj_factor_d l B j N p f where
  high : M.mem η ν
  move : Rd_entry_d κ ν f
  height : Rd_entry_d η ξ f
  fixed : ∀ i, M.mem i κ → Rd_entry_d i i f
  pool : Rd_entry_d S G f
  part : Rd_entry_d E H f
  elementary : Dj_elementary_d l ω E H f
  filter : Ed_filter_d (kp_pair_l l) f κ κ U

namespace Dj_reduction_d
include hw hd bad g

theoremₛ transition_l (h : Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ)
    (q : Dj_factor_d k B j N p f) :
    Dj_transition_d k ω κ ν η ξ B j N p S G E H U f := by
  have a := g.toDj_lift_d
  have b := h.toDj_lift_d
  have e := q.point η (a.toLr_map_d.src_l a.image)
  have en := (b.toLr_map_d.mem_l Z hw e b.move).mpr (a.below_l Z hd)
  obtain ⟨_, mv, ht, fix⟩ := q.critical_l C hw a b
  exact ⟨q, en, mv, ht, fix, q.at_l C a b g.pool h.pool, q.at_l C a b g.part h.part,
    q.elementary_l C hw a.toDj_hull_map_d b.toLr_map_d g.elementary h.elementary g.part h.part,
    q.filter_l C hw a b g.filter⟩

include inf wm in
theoremₛ extend_l {R} (no : ¬ Im_measurable_d Z)
    (extra : M.CardinalLessOrEqual I R μ) (Ψ : List Lr_formula) :
    ∃ ν ξ N p L D V G H f, Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ ∧
      (M.IsRegularCardinal I μ → Dj_prepared_d k ω μ N p) ∧
      Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y p) ∧ ∀ y, M.mem y R → ∃ x, Rd_entry_d x y p := by
  obtain_dep ⟨T, tm, reserve⟩ := g.toDj_lift_d.factor_reserve_l C hw inf
  obtainₛ W, un := ⟪T ∪ R⟫
  obtain_dep ⟨ν, ξ, N, p, L, D, V, G, P', H, F', h, prepared, cov, hit⟩ :=
    bad.reduce_l C hw inf wm hd no (ZF.infinite_union_two_l I Z hw inf tm extra un) Ψ
  have pe : P' = P := Z.1.eq_of_same_members _ _ fun x => (h.basis x).trans (g.basis x).symm
  have fe : F' = F := Z.1.eq_of_same_members _ _ fun x => (h.targetPart x).trans (g.targetPart x).symm
  subst P' F'
  obtain_dep ⟨f, q⟩ := reserve h.toDj_lift_d (fun y yt => hit y ((un y).mpr (.inl yt)))
  exact ⟨ν, ξ, N, p, L, D, V, G, H, f, h, prepared, g.transition_l C hw hd bad h q, cov,
    fun y yr => hit y ((un y).mpr (.inr yr))⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
