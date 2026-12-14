import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleIteration

/-! # K 后继处含 Hδ 的可迭代层不可能再延长

先逐个编号 ξ<δ；没有一张层内的编号表。若小层是更大可迭代
δ 层的元素，恰会在后者给出一张被禁止的面板。 -/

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


theoremₛ Dj_local_stage_d.scale_total_l
    {v : D.Domain} (iv : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (s : Dj_local_stage_d k ω δ Y V) :
    ∀ ξ, M.mem ξ δ → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ v.val := by
  intro ξ xd
  have im := dj_core_inner_l Z ω
  let u : D.Domain := ⟨ξ,dj_core_ordinal_l Z ξ (hd.1.mem xd)⟩
  have ou := (KP.kp_ord_image_l l k ι im.inj im.full (a := u)).mpr (hd.1.mem xd)
  obtain_dep ⟨f,inj⟩ := (next.2 u ou).mp xd
  have raw := KP.kp_injection_image_l l k ι im.inj im.full inj
  have vd : M.mem v.val δ := (next.2 v iv.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have bd : ∃ a : D.Domain, D.mem a t ∧ M.MemberSubset ξ a.val ∧ M.MemberSubset v.val a.val := by
    rcases KP.ordinal_trichotomy_l k (hd.1.mem xd) (hd.1.mem vd) with eq | lt | gt
    · exact ⟨v,vd,eq ▸ (fun _ h => h),fun _ h => h⟩
    · exact ⟨v,vd,(hd.1.mem vd).transitive _ lt,fun _ h => h⟩
    · exact ⟨u,xd,fun _ h => h,(hd.1.mem xd).transitive _ gt⟩
  obtain_dep ⟨a,ad,xa,va⟩ := bd
  let ιa := a.val
  obtainₛ P,sq := ⟪ιa ×ₖ ιa⟫
  have low : M.MemberSubset f.val P := by
    intro p pf
    obtain_dep ⟨x,xx,y,yv,pair⟩ := (fn0_of_function_l k raw.1).1 p pf
    exact (sq p).mpr ⟨x,xa x xx,y,va y yv,pair⟩
  have fh := dj_bounded_hered_l C hw (d := t) (v := a)
    ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) (next.isCardinal W J) ad sq f.property (.inr low)
  exact ⟨f.val,s.2.2.2 _ fh,raw⟩

theoremₛ Dj_local_stage_d.no_extension_l {X U}
    {v : D.Domain} (iv : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (s : Dj_local_stage_d k ω δ Y V) (it : Dj_iterable_d k δ X U)
    (ux : M.MemberSubset U X) (sub : M.MemberSubset Y X) :
    ¬ M.mem Y X := by
  have vd : M.mem v.val δ := (next.2 v iv.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  exact it.no_number_part_l Z ux vd sub (s.scale_total_l C hw inf hd iv next)

end YesMetaZFC.SetTheory.InnerModel
