import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePartFrame
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentRank
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTrace
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 首次失去小覆盖处不存在 K 中的全图

限制到每个真初段能逐次取得 K 中的图，不等于在 K 中有一列这样的图。
这里甚至排除 K 中存在任一以背景小定义域覆盖全部所需像的函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
include hw

theoremₛ Dj_lift_d.no_recovery_l (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (om : M.IsOrdinal μ) {r Y V} (cy : Dj_core_d k ω Y) (cv : Dj_core_d k ω V)
    (small : M.CardinalLessOrEqual I Y μ) (fn : M.IsSetFunctionFromTo I r Y V)
    (all : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → ∃ z, Rd_entry_d z y r) :
    ¬ Dj_core_d k ω r := by
  intro cr
  let R : D.Domain := ⟨r,cr⟩
  let a : D.Domain := ⟨Y,cy⟩
  let b : D.Domain := ⟨V,cv⟩
  have ff := dj_function_read_l Z hw (a := a) (b := b) (h := R) (fn0_of_function_l k fn)
  have im := dj_core_inner_l Z ω
  obtainₛ L,ran := ⟪ranₛ(R)⟫ via W, ff
  have edge : M.IsRangeOf I L.val r := by
    intro y
    constructor
    · intro hy
      let v : D.Domain := ⟨y,L.property.transitive_l Z hy⟩
      obtain_dep ⟨x,xv⟩ := (ran v).mp hy
      exact ⟨x.val,KP.kp_edge_image_l l k Subtype.val im.inj im.full xv⟩
    · rintro ⟨x,xy⟩
      have xa := fn.input_mem_of_pairMember xy
      let i : D.Domain := ⟨x,cy.transitive_l Z xa⟩
      obtain_dep ⟨v,_,iv⟩ := ff.2.2 i xa
      have eq := fn.1.2 x v.val y (KP.kp_edge_image_l l k Subtype.val im.inj im.full iv) xy
      exact eq ▸ (show M.mem v.val L.val from (ran v).mpr ⟨i,iv⟩)
  exact g.large ⟨L.val,L.property,ZF.range_size_l I Z om small fn edge,
    fun x xe y xy => (edge y).mpr (all x xe y xy)⟩

theoremₛ Dj_lift_d.no_top_trace_l (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (om : M.IsOrdinal μ) {r} (res : M.IsRestrictionOf I r j η) : ¬ Dj_core_d k ω r := by
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := m.graph
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have sub := m.trans η (m.src_l g.image)
  have f := res.isSetFunctionFromTo map.1.1 sub
  have fn : M.IsSetFunctionFromTo I r η τ := by
    refine ⟨f.1,f.2.1,fun x xe => ?_⟩
    obtain_dep ⟨y,xy⟩ := m.value_l (sub x xe)
    exact ⟨y,(m.mem_l Z hw xy g.image).mp xe,(res.2 x y).mpr ⟨xe,xy⟩⟩
  obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨_,sz⟩ := g.size
  exact g.no_recovery_l Z hw om (dj_core_ordinal_l Z _ g.height) (dj_core_ordinal_l Z _ lim.1)
    (ZF.exists_compositionInjection Z I inc sz) fn (fun x xe y xy =>
      ⟨x,(res.2 x y).mpr ⟨xe,xy⟩⟩)

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf hd bad g

namespace Dj_reduction_d

theoremₛ part_proper_l {r} (res : M.IsRestrictionOf I r j E) : ¬ Dj_core_d k ω r := by
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := m.graph
  have sub : M.MemberSubset E B := fun x xe => g.subLevel x (g.subPart x xe)
  have f := res.isSetFunctionFromTo map.1.1 sub
  have fn : M.IsSetFunctionFromTo I r E F := by
    refine ⟨f.1,f.2.1,fun x xe => ?_⟩
    obtain_dep ⟨y,xy⟩ := m.value_l (sub x xe)
    exact ⟨y,(m.mem_l Z hw xy g.part).mp xe,(res.2 x y).mpr ⟨xe,xy⟩⟩
  obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨_,sz⟩ := g.size
  exact g.toDj_lift_d.no_recovery_l Z hw inf.1.1 g.smallPart g.largePart
    (ZF.exists_compositionInjection Z I inc sz) fn (fun x xa y xy =>
      ⟨x,(res.2 x y).mpr ⟨((g.part_height_l C hw inf hd bad x).mp xa).1,xy⟩⟩)

theoremₛ traces_l
    (next : D.IsHartogsNumber J t ⟨δ,dj_core_ordinal_l Z _ hd.1⟩) :
    (∀ b, M.mem b η → ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j b) ∧
      (∀ r, M.IsRestrictionOf I r j η → ¬ Dj_core_d k ω r) ∧
      (∀ r, M.IsRestrictionOf I r j E → ¬ Dj_core_d k ω r) :=
  ⟨fun b be => g.trace_l Z hw hd.1 bad.ordinal ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) next
      (((g.part_height_l C hw inf hd bad b).mp be).1),
    fun _ => g.toDj_lift_d.no_top_trace_l Z hw inf.1.1,
    fun _ => g.part_proper_l C hw inf hd bad⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
