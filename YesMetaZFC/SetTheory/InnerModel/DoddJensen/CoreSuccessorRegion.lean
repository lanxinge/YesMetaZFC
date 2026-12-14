import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRegion
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # K 后继遗传片段的一阶刻画

基数、后继和遗传界统一用属于 K 的单射读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ η δ E H P r s b c f A B R : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

variable (p : M.Models KP) in
set_predicate Dj_successor_region_d / dj_successor_region_m (ω κ η E) in M using p,p.1 :=
  ⟪KP.ord0_sat_l(κ) ∧ (∀ i ∈ κ, ¬ Dj_small_d(ω,i,κ)) ∧ KP.ord0_sat_l(η) ∧
    (∀ i, KP.ord0_sat_l(i) → (i ∈ η ↔ Dj_small_d(ω,κ,i))) ∧
    ∀ x, x ∈ E ↔ Dj_hered_d(ω,η,x)⟫

theoremₛ dj_successor_region_l :
    Dj_successor_region_d k ω κ η E ↔
    ∃ v a U : D.Domain, v.val = κ ∧ a.val = η ∧ U.val = E ∧
      D.IsCardinal J v ∧ D.IsHartogsNumber J a v ∧ H_d J a U := by
  have im := dj_core_inner_l Z ω
  have ord {x : D.Domain} := KP.kp_ord_image_l l k e im.inj im.full (a := x)
  constructor
  · rintro ⟨ok,card,oa,read,h⟩
    let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ ok⟩
    let a : D.Domain := ⟨η,dj_core_ordinal_l Z η oa⟩
    have cv : D.IsCardinal J v := by
      refine ⟨ord.mpr ok,fun i iv eq => ?_⟩
      obtain_dep ⟨f,bij⟩ := eq.symm W J
      exact card i.val iv (dj_core_small_l Z hw (a := v) (d := i) ⟨f,bij.1⟩)
    have ha : D.IsHartogsNumber J a v := by
      refine ⟨ord.mpr oa,fun i oi => ?_⟩
      exact (read i.val (ord.mp oi)).trans ⟨dj_small_core_l Z hw (a := i) (d := v),
        dj_core_small_l Z hw (a := i) (d := v)⟩
    obtain_dep ⟨U,hh⟩ := ZF.h_exists_l J W (ha.isCardinal W J)
    exact ⟨v,a,U,rfl,rfl,Z.1.eq_of_same_members _ _ (fun x =>
      (dj_region_l Z hw hh x).trans (h x).symm),cv,ha,hh⟩
  · rintro ⟨v,a,U,rfl,rfl,rfl,cv,ha,hh⟩
    refine ⟨ord.mp cv.1,?_,ord.mp ha.1,?_,dj_region_l Z hw hh⟩
    · intro i iv small
      let x : D.Domain := ⟨i,v.property.transitive_l Z iv⟩
      exact ZF.cardinal_not_le_member_l J W cv (μ := x) iv (dj_small_core_l Z hw (a := v) (d := x) small)
    intro i oi
    let x : D.Domain := ⟨i,dj_core_ordinal_l Z i oi⟩
    exact (ha.2 x (ord.mpr oi)).trans ⟨dj_core_small_l Z hw (a := x) (d := v),
      dj_small_core_l Z hw (a := x) (d := v)⟩

end YesMetaZFC.SetTheory.InnerModel
