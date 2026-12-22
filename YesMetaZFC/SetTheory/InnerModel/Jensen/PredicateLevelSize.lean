import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelNumber
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 任意谓词的 Jensen 层基数界

宏层的序数高度是 ω · a。把旧层在自身的后继内单射到这一高度，
再用无限基数乘法估计大小。谓词本身无需有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}

include Z in
/-- 非空宏层的序数截面是非零极限序数。 -/
theoremₛ Ra_height_d.nonempty_limit_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ht : Ra_height_d θ X) (xx : M.mem x X) : M.IsLimitOrdinal θ := by
  have tr := ja_value_trans_l K lx
  have o := KP.ordinal_of_transitive_l k (A := θ)
    (fun i hi j ji => (ht j).mpr ⟨tr i ((ht i).mp hi).1 j ji,((ht i).mp hi).2.mem ji⟩)
    (fun i hi => ((ht i).mp hi).2)
  obtainₛ e,zero := ⟪∅[M]⟫
  have ex := ja_natural_mem_l Z lx xx (KP.n0_empty_l zero)
  refine ⟨o,⟨e,(ht e).mpr ⟨ex,Structure.IsOrdinal.of_no_members zero⟩⟩,fun i it => ?_⟩
  obtain_dep ⟨j,oj,ij⟩ := KP.ordinal_successor_l k (o.mem it)
  exact ⟨j,(ht j).mpr ⟨rd_succ_closed_l k (ja_value_closed_l K oa lx).1
    ((ht i).mp it).1 ij,oj⟩,ij.predecessor_mem⟩

/-- 只要宏指标的基数不超过无限基数 κ，整层的基数也不超过 κ。 -/
theoremₛ ja_cardinal_bound_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (size : M.CardinalLessOrEqual I a κ) :
    M.CardinalLessOrEqual I X κ := by
  by_cases ne : ∃ x, M.mem x X
  · obtain_dep ⟨x,xx⟩ := ne
    obtain_dep ⟨θ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
    have ht := ja_height_l Z hw oa mul lx
    have lim := ht.nonempty_limit_l Z oa lx xx
    obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
    obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K A b
    obtain_dep ⟨f,_,num⟩ := ja_level_number_l Z hw oa lx lim ht ob ly
      (ja_value_mem_l K ab.predecessor_mem lx ly)
    obtainₛ P,prod := ⟪ω × a⟫ using I
    have eq := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z I (hw.isOrdinal k) oa prod mul
    obtain_dep ⟨_,inv⟩ := eq.symm Z I
    obtain_dep ⟨_,code⟩ := ZF.infinite_product_l I Z hw inf inf.2 size prod
    obtain_dep ⟨_,h⟩ := ZF.exists_compositionInjection Z I num inv.1
    exact ZF.exists_compositionInjection Z I h code
  · exact ZF.exists_inclusionInjection Z I (fun x hx => (ne ⟨x,hx⟩).elim)

end YesMetaZFC.SetTheory.InnerModel
