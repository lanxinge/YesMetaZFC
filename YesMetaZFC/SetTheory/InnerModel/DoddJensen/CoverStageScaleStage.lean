import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleReserve

/-! # 从同次壳的 K 后继编号读出临界点的共尾数

不要求收齐编号的表在源层内，也不要求 κ 在 K 内是基数。
外层 Y 只用来接收每一个编号，小层 X 沿同一张 j 逐个反射。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
include hw


variable {μ δ κ B j X Y V R : M.Domain} {Φ : List Lr_formula}
  (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
local_alias "t" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include inf hd


theoremₛ Dj_hull_map_d.scale_stage_l (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    {v : D.Domain} (iv : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (hit : ∃ z, Rd_entry_d z v.val j)
    (s₀ : Dj_local_stage_d k ω δ Y V) (xy : Rd_entry_d X Y j)
    {H T U W m a F} (wk : Lr_wide_d ω κ) (src : Dj_stage_d κ X W)
    (oa : M.IsOrdinal a) (lh : Ja_value_d F a H)
    (same : ∀ u, Ra_bounded_d κ u → (M.mem u H ↔ M.mem u X))
    (s : Dj_bounded_map_d H T m) (move : Rd_entry_d κ δ m)
    (fix : ∀ i, M.mem i κ → Rd_entry_d i i m) (level : Ra_level_d U T)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X) :
    M.mem v.val κ ∧ (∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v.val) ∧
    Dj_scale_cut_d k κ v.val H ∧ M.IsLimitOrdinal a ∧
      ∀ α, Lr_wide_d α a ↔ Lr_wide_d α κ := by
  obtain ⟨vk,num⟩ := g.scale_numbers_l C hw inf hd iv next hit s₀ xy
  have localNum : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ v.val := by
    intro ξ xk
    obtain_dep ⟨f,fx,raw⟩ := num ξ xk
    have bd : Ra_bounded_d κ f := by
      right
      intro p pf
      obtain_dep ⟨x,xx,y,yv,pair⟩ := (fn0_of_function_l k raw.1).1 p pf
      exact ⟨x,g.limit.1.transitive ξ xk x xx,y,g.limit.1.transitive _ vk y yv,pair⟩
    exact ⟨f,(same f bd).mpr fx,raw⟩
  have cut := s.scale_cut_l Z src vk g.upper move (fix _ vk) hd.1 level low localNum
  obtain_dep ⟨f,fh,_⟩ := localNum _ vk
  have lim := cut.limit_l C hw wk oa lh ⟨f,fh⟩
  exact ⟨vk,num,cut,lim,cut.height_iff_l C lim lh g.limit⟩

end YesMetaZFC.SetTheory.InnerModel
