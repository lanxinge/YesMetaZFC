import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMapTrace

/-! # 取逆坍塌前预留 K 的前驱基数

δ 为 K 内后继时只须一个预留点。不把整张大小表或整个 Hδ 当作
新前提：每个逐点单射都从 Hδ 取到，再沿所选的同一张 j 拉回。 -/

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

theoremₛ dj_stage_scale_reserve_l (extra : M.CardinalLessOrEqual I R μ) :
    ∃ F, M.CardinalLessOrEqual I F μ ∧ M.MemberSubset R F ∧
      ((∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v) →
        ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v ∧ M.mem v.val F) := by
  by_cases pred : ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v
  · obtain_dep ⟨v,iv,next⟩ := pred
    obtainₛ F, ins := ⟪R ∪ {v.val}⟫
    exact ⟨F,ZF.infinite_insert_l I Z hw inf extra ins,
      fun x hx => (ins x).mpr (.inl hx), fun _ => ⟨v,iv,next,(ins v.val).mpr (.inr rfl)⟩⟩
  exact ⟨R,extra,fun _ h => h, fun h => (pred h).elim⟩

theoremₛ Dj_hull_map_d.scale_numbers_l (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    {v : D.Domain} (iv : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (hit : ∃ z, Rd_entry_d z v.val j)
    (s₀ : Dj_local_stage_d k ω δ Y V) (xy : Rd_entry_d X Y j) :
    M.mem v.val κ ∧ ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v.val := by
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l l k ι im.inj im.full (a := v)).mp iv.1.1
  have vd : M.mem v.val δ := (next.2 v iv.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have vv := (g.fix_small_l C hw ov.transitive ((hd.2 v.val ov).mp vd) hit).1
  have vk := (g.toLr_map_d.mem_l Z hw vv g.move).mpr vd
  refine ⟨vk,?_⟩
  intro ξ xk
  let u : D.Domain := ⟨ξ,dj_core_ordinal_l Z ξ (g.limit.1.mem xk)⟩
  let q : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have ou := (KP.kp_ord_image_l l k ι im.inj im.full (a := u)).mpr (g.limit.1.mem xk)
  obtain_dep ⟨f,inj⟩ := (next.2 u ou).mp (hd.1.transitive _ g.upper _ xk)
  have raw := KP.kp_injection_image_l l k ι im.inj im.full inj
  obtainₛ P,sq := ⟪κ ×ₖ κ⟫
  have low : M.MemberSubset f.val P := by
    intro p pf
    obtain_dep ⟨x,xx,y,yv,pair⟩ := (fn0_of_function_l k raw.1).1 p pf
    exact (sq p).mpr ⟨x,g.limit.1.transitive ξ xk x xx,y,g.limit.1.transitive _ vk y yv,pair⟩
  have fh := dj_bounded_hered_l C hw (d := t) (v := q)
    ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) (next.isCardinal W J) g.upper sq f.property (.inr low)
  exact dj_pull_number_l Z hw g.toLr_map_d xy vv (g.fixed ξ xk) ⟨f.val,s₀.2.2.2 _ fh,raw⟩

end YesMetaZFC.SetTheory.InnerModel
