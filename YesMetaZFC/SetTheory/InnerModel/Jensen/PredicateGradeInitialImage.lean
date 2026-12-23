import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 投射初段上的逐点取像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j i x y a b δ A V z α β B T U W ρ ν K ε : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 源投射层的每个元素都落在较低的某一真实初段。
把该段的构造历史和它的实际序数高度一起送出，即知像落在目标层。
只需投射以下各个序数的像落在目标界内。 -/
theoremₛ Ra_delta_map_d.prefix_l (hw : M.IsOmega ω) (map : Ra_delta_map_d k X Y j)
    (fin : Ra_fin_map_d k X A Y B j) (tx : M.TransitiveSet X) (cl : Ra_closed_d A X)
    (lim : M.IsLimitOrdinal α) (lu : Ja_value_d A α U) (hu : Ra_height_d ρ U)
    (ux : M.MemberSubset U X) (ob : M.IsOrdinal β) (lv : Ja_value_d B β V)
    (hv : Ra_height_d ν V) (on' : M.IsOrdinal ν)
    (step : ∀ i y, M.mem i ρ → Rd_entry_d i y j → M.mem y ν)
    (xu : M.mem x U) (xy : Rd_entry_d x y j) : M.mem y V := by
  haveₛ⟨a,aa,T,lt,xt⟩ := (ja_limit_l K lim lu _).mp xu
  have tu := ja_value_mem_l K aa lt lu
  have oa := lim.1.mem aa
  haveₛ⟨δ,du,part⟩ := ja_ordinal_part_l Z lim.1 lu tu
  have ht : Ra_height_d δ T := part
  have dr := (hu _).mpr ⟨du,(ht.nonempty_limit_l Z oa lt xt).1⟩
  haveₛ⟨b,_,ab⟩ := map.inject.1.2.2 _ (ux _ (ja_value_ordinals_l K lim.1 lu a aa))
  haveₛ⟨W,_,tw⟩ := map.inject.1.2.2 _ (ux _ tu)
  haveₛ⟨ε,_,de⟩ := map.inject.1.2.2 _ (ux _ du)
  haveₛ⟨_,_,_,hist,_⟩ := map.history_l Z fin tx cl oa lt ab tw
  have lw := (ra_history_sound_l Z hist).1
  have hw' := map.height_l k de tw ht
  have ord : M.IsOrdinal b := by
    transferₛ from oa via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have le := ja_index_le_of_ordinals_l Z hw ord ob lw lv fun z zw oz =>
    ((hv _).mp (on'.transitive _ (step _ _ dr de) _ ((hw' z).mpr ⟨zw,oz⟩))).1
  exact ja_value_mono_l K le lw lv _ ((fin.member xy tw).mp xt)

end YesMetaZFC.SetTheory.InnerModel
