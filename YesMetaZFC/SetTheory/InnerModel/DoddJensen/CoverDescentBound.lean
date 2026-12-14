import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescent

/-! # 把最早的无极小元函数集压到 δ 以下

下一张图固定前一张图的定义域，故也固定原滤子。将下降集的成员
逐个拉回 K。若其序数界是最小的，拉回后的界不可能更小。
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
namespace Dj_reduction_d
include hw inf wm hd bad g

theoremₛ descent_bound_l {α} (no : ¬ Im_measurable_d Z)
    (oa : M.IsOrdinal α) (desc : Dj_descent_d k ω κ U α)
    (first : ∀ a, M.mem a α → ¬ Dj_descent_d k ω κ U a) :
    M.mem α δ ∧ ∃ ν ξ N p L D V G H f W,
      Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Φ ∧
      Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧
      M.mem α ν ∧ Rd_entry_d U U p ∧ M.mem W N ∧ Dj_down_d κ U α W ∧
      ∀ z, M.mem z W → Dj_core_d k ω z := by
  obtain_dep ⟨Y, down, core⟩ := desc
  obtainₛ R, add := ⟪μ ∪ {α}⟫
  obtainₛ R', put := ⟪R ∪ {U}⟫
  obtainₛ T, ins := ⟪R' ∪ {Y}⟫
  have self := ZF.exists_inclusionInjection Z I (source := μ) (target := μ) (fun _ h => h)
  have sm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf self add) put
  obtain_dep ⟨ν, ξ, N, p, L, D, V, G, H, f, h, q, _, hit⟩ :=
    g.extend_l C hw inf wm hd bad no (ZF.infinite_insert_l I Z hw inf sm ins) Φ
  obtain_dep ⟨a, aa⟩ := hit α ((ins α).mpr (.inl ((put α).mpr (.inl ((add α).mpr (.inr rfl))))))
  obtain_dep ⟨U₀, uu⟩ := hit U ((ins U).mpr (.inl ((put U).mpr (.inr rfl))))
  obtain_dep ⟨W, wy⟩ := hit Y ((ins Y).mpr (.inr rfl))
  have m := h.toLr_map_d
  obtain_dep ⟨_, _, _, _, _, tr, src, dst, map, _⟩ := m.graph
  have ub : M.MemberSubset U B := by
    intro x xu
    obtain_dep ⟨_, y, xy, _⟩ := (g.filter x).mp xu
    exact g.toLr_map_d.src_l xy
  have sub := (map.subset_l Z hw m.trans tr src dst uu q.small).mpr ub
  have fix := map.fixed_subset_l Z hw m.trans tr src dst q.small q.point (m.src_l uu) sub
  have eq := m.unique_l fix uu
  subst U₀
  have kk := q.point κ (g.toLr_map_d.src_l g.move)
  have small := (dj_down_image_l Z hw m kk uu aa wy).mpr down
  have low z (zw : M.mem z W) : Dj_core_d k ω z := by
    obtain_dep ⟨y, zy⟩ := m.value_l (m.trans W (m.src_l wy) z zw)
    exact h.pull z y zy (core y ((m.mem_l Z hw zy wy).mp zw))
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have ord := m.delta_l Z hw (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l ..) (ρ a) (ρ α) (fun _ => aa)
  have o : M.IsOrdinal a := (KP.ord0_sat_l k (ρ a) .newest).mp
    (ord.mpr ((KP.ord0_sat_l k (ρ α) .newest).mpr oa))
  have le := map.ordinal_le_l Z hw m.trans tr src dst aa o
  have eq : a = α := by
    rcases KP.ordinal_trichotomy_l k o oa with e | lt | gt
    · exact e
    · exact (first a lt ⟨W, small, low⟩).elim
    · exact (KP.mem_irrefl_d k α (le α gt)).elim
  subst a
  obtainₛ _, i := ⟪α ↪ N⟫ using I via (m.trans α (m.src_l aa))
  obtain_dep ⟨_, j⟩ := h.size
  have ad := (hd.2 α oa).mpr (ZF.exists_compositionInjection Z I i j)
  exact ⟨ad, ν, ξ, N, p, L, D, V, G, H, f, W, h, q, (m.mem_l Z hw aa h.move).mpr ad,
    uu, m.src_l wy, small, low⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
