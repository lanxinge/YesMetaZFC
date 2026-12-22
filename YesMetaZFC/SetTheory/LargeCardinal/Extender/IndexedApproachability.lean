import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentApproachability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedInterpretation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutHeight

/-! # 后继索引的直接可逼近性

原始行号为目标中 χ 的后继时，由片段得到一条序型至多 b 的 club。
若旧层高度 ν 超过 χ 且 κ 子集未增加，则 ν 已等于行号。
这里不需要事先把 κ 假定为原层基数。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {κ ν U W : M.Domain}

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc high bound


variable (trace : Eg_trace_d ω d β X j F)
include trace

theoremₛ Eg_hull_d.indexed_club_l :
    Ra_card_d χ X ∧ Ra_local_size_d χ β X ∧
      ∃ b J, M.mem d b ∧ M.mem b χ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
        Ra_approach_d k b β X J ∧ ∀ μ ν, M.IsCofinality I μ b → M.IsCofinality I ν β → μ = ν := by
  have ob := card.2.1
  obtain_dep ⟨C,lc⟩ := ja_value_exists_l K A d
  have cx := ja_value_mem_l K (ob.transitive χ cb d dc) lc lx
  obtain_dep ⟨E,_,ce⟩ := emb.inject.1.2.2 C cx
  obtain_dep ⟨ay,cd,le,bd,lim,ht,_⟩ := span.raw_cut_l Z hw oy ly lx acc cb card small emb fin crit dc high bound lc ce
  obtain_dep ⟨cc,same,low,b,V,db,bc,bcx,size,lb,lv,_,agree,_⟩ :=
    span.indexed_fragments_l Z hw oy ly ay lx cb card small emb crit dc high bound trace
  have xe := ja_value_mono_l K bd lx le
  obtain_dep ⟨J,club,cf⟩ := span.fragment_club_l Z hw lim lx ht oy ly same lb lv (ob.transitive χ cb b bc)
    agree (ja_value_mem_l K db lc lv) (ja_value_ordinals_l K crit.ordinal lc) ce xe emb crit
    (crit.ordinal_image.transitive χ cd) (ob.transitive χ cb) ob bound trace
  exact ⟨cc,low,b,J,db,bc,bcx,size,club,cf⟩

omit lx in
/-- 若自然长度低于旧高度，直接把片段 club 放回旧层。 -/
theoremₛ Eg_hull_d.below_cut_l (ln : M.IsLimitOrdinal ν) (lu : InnerModel.Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (s : Ra_power_cut_d A ν U κ β X) (cn : M.mem χ ν) :
    ν = β ∧ M.MemberSubset χ κ ∧ ∃ J, Ra_approach_d k κ ν U J := by
  obtain_dep ⟨cc,low,b,J,_,bc,_,_,⟨club,⟨τ,r,rank,sub⟩,cuts⟩,_⟩ :=
    span.indexed_club_l Z hw oy ly s.level acc cb card small emb fin crit dc high bound trace
  obtain ⟨ck,eq⟩ := s.end_l Z hw ln lu ht kn num cn cc low
  subst ν
  obtain rfl := ja_value_unique_l K lu s.level
  exact ⟨rfl,ck,J,club,⟨τ,r,rank,fun y h => ck y (cc.2.1.transitive b bc y (sub y h))⟩,cuts⟩

end YesMetaZFC.SetTheory.LargeCardinal
