import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTightMouse

/-! # 在取壳前保留一个生成整个遗传片段的传递集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A R T Q U Y : M.Domain} {Φ : List Lr_formula}
   (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw

variable (hd : M.IsHartogsNumber I δ μ)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hd

omit hd in
theoremₛ dj_core_regular_l {v} (reg : M.IsRegularCardinal I v.val) : D.IsRegularCardinal J v := by
  apply Dj_lift_d.core_regular_l Z hw reg.isLimitOrdinal
  intro a f av _ fn co
  obtainₛ R, ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨b, bv, sub⟩ := (reg.range_bounded_of_domain_mem Z I av fn ran).exists_bound
  obtain_dep ⟨i, _, y, _, iy, by'⟩ := co b bv
  rcases sub y ((ran y).mpr ⟨i, iy⟩) with eq | yb
  · exact KP.mem_irrefl_d k b (eq ▸ by')
  · exact KP.mem_irrefl_d k b ((reg.isCardinal.1.mem bv).transitive y yb b by')

/-- 除了底集还保留它在 K 中的编号界。这保证选出的编号界严格低于临界点。 -/
theoremₛ dj_seed_reserve_l (inf : M.IsInfiniteCardinal I ω μ) (extra : M.CardinalLessOrEqual I R μ) :
    ∃ E, M.CardinalLessOrEqual I E μ ∧ M.MemberSubset R E ∧
      ((∃ i T, M.mem i δ ∧ Dj_local_seed_d k ω i δ T ∧ M.mem i E ∧ M.mem T E) ∨
        ∃ Y U, Dj_local_stage_d k ω δ Y U) := by
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)
  rcases dj_local_structure_l C hw wd reg with ⟨i, T, id', seed⟩ | stage
  · obtainₛ F, ins := ⟪R ∪ {i}⟫
    obtainₛ E, add := ⟪F ∪ {T}⟫
    exact ⟨E, ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra ins) add,
      fun x hx => (add x).mpr (.inl ((ins x).mpr (.inl hx))),
      .inl ⟨i, T, id', seed, (add i).mpr (.inl ((ins i).mpr (.inr rfl))), (add T).mpr (.inr rfl)⟩⟩
  · exact ⟨R, extra, fun _ h => h, .inr stage⟩

omit hd in
theoremₛ Dj_hull_map_d.fix_small_l (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (tr : M.TransitiveSet T) (tm : M.CardinalLessOrEqual I T μ) (hit : ∃ S, Rd_entry_d S T j) :
    Rd_entry_d T T j ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  have m := g.toLr_map_d
  obtain_dep ⟨S, st⟩ := hit
  have fix := (m.fixed_l Z hw tr (fun x xt => (g.capture st tm x xt).imp fun _ h => h.2)).2
  have eq : S = T := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xs
      obtain_dep ⟨y, xy⟩ := m.value_l (g.trans S (m.src_l st) x xs)
      have yt := (m.mem_l Z hw xy st).mp xs
      exact (m.inj_l xy (fix y yt)).symm ▸ yt
    · exact fun xt => (m.mem_l Z hw (fix x xt) st).mpr xt
  exact ⟨eq ▸ st, fix⟩

theoremₛ Dj_hull_map_d.fixed_seed_l {v} (g)
    (vd : M.mem v δ) (vi : ∃ x, Rd_entry_d x v j) (seed : Dj_local_seed_d k ω v δ T) (hit) :
    M.mem v κ ∧ Rd_entry_d T T j ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  obtain_dep ⟨_, _, tv⟩ := seed.2.1.2
  obtain_dep ⟨_, vm⟩ := (hd.2 v (hd.1.mem vd)).mp vd
  have tm := ZF.exists_compositionInjection Z I tv vm
  have m := g.toLr_map_d
  obtain_dep ⟨x, xv⟩ := vi
  have xk := (m.mem_l Z hw xv g.move).mpr vd
  have vk : M.mem v κ := m.unique_l (g.fixed x xk) xv ▸ xk
  exact ⟨vk, g.fix_small_l C hw seed.1 tm hit⟩

end YesMetaZFC.SetTheory.InnerModel
