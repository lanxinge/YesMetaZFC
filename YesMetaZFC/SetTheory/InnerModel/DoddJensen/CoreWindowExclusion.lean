import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderSupport

/-! # 两张图不能同时满足的下降条件

如果后一张图的临界点超过前一张图的统一支撑界，则容纳上方下降代表的
小壳不可能在全部二元关系上和两张图相容。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t d V L P F : D.Domain} {a S : M.Domain}
variable {κ ν δ E H Y r s G T b : M.Domain}
  (w : Dj_window_model_d l o t P F V d L)
  (left : Dj_frame_d k κ E δ Y r) (right : Dj_frame_d k ν H δ Y s)
  (fix : ∀ i, M.mem i ν → Rd_entry_d i i s)
  (nd : M.MemberSubset ν δ)
  (lower : Dj_support_bound_d k ω κ r P.val δ b) (bn : M.MemberSubset b ν)
  (chain : Dj_long_chain_d k ω ν s δ t.val G T)
  (rows : ∀ i f, Rd_entry_d i f G → M.mem f F.val)
include w left right fix nd lower bn chain rows

theoremₛ Dj_window_model_d.exclude_l {μ} (hd : M.IsHartogsNumber I δ μ)
    (src : Smem_d I c B R) (map : Smap_d I ω c d.val B V.val j)
    (tr : M.TransitiveSet B) (small : M.CardinalLessOrEqual I B μ)
    (kn : Rd_entry_d κ ν j) (wk : M.mem ω κ)
    (at' : Rd_entry_d a t.val j) (sp : Rd_entry_d S P.val j)
    (hit : ∀ i f, Rd_entry_d i f G → ∃ g, Rd_entry_d g f j) :
    ¬ Dj_compatible_d k ν r s j := by
  intro h
  have im := dj_core_inner_l Z ω
  have m := map.inner_map_l e im.inj im.full W Z (o := o) hw w.trans src w.model tr
    (tr κ (map.1.1.input_mem_of_pairMember kn) ω wk) w.native
  obtain_dep ⟨front,sub,inside,recover⟩ := w.image_l C hw src map m at' sp
  have oa := ((m.limit_l Z hw at').mpr ((KP.kp_limit_image_l l k e im.inj im.full).mp w.height)).1
  obtainₛ _,inc := ⟪a ↪ B⟫ using I via (tr a (m.src_l at'))
  obtain_dep ⟨_,num⟩ := small
  have ad := (hd.2 a oa).mpr (ZF.exists_compositionInjection Z I inc num)
  apply h.exclude_l Z hw m left right kn at' fix nd inside bn
  apply lower a ad S front sub
  apply h.pull_l Z hw m left right kn at' chain
  intro i f edge
  obtain_dep ⟨g,gf⟩ := hit i f edge
  exact ⟨g,gf,recover g f gf (rows i f edge)⟩

end YesMetaZFC.SetTheory.InnerModel
