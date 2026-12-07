import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.OrdinalCardinality
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

/-! # 选择公理下实际集合的基数代表 -/
namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

/-- 先对内部序数枚举选截面，再取其实际值域的序型和初始序数。 -/
theorem cardinal_rep_l (I : 𝒞.Interpretation M) (CM : M.Models ZFC) (A : M.Domain) :
    ∃ κ, M.IsCardinalOf I κ A := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨ν,g,o,fg,onto⟩ := ZFC.ordinal_enum_l CM I A
  obtain ⟨e,ie⟩ := ZFC.surjection_bound_l I CM fg onto
  obtain ⟨V,range⟩ := ZF.exists_range_of_setFunction Z I ie.1.1 ie.1.2.1
  have sub : M.MemberSubset V ν := fun x hx =>
    ((range x).mp hx).elim fun _ edge => ie.1.output_mem_of_pairMember edge
  have bij : M.IsSetBijectionFromTo I e A V :=
    ⟨⟨⟨ie.1.1,ie.1.2.1,fun x hx => (ie.1.2.2 x hx).imp
      fun y hy => ⟨(range y).mpr ⟨x,hy.2⟩,hy.2⟩⟩,ie.2⟩,
      fun y hy => ((range y).mp hy).imp fun x xy => ⟨ie.1.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨_,β,_,well,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I o sub
  obtain_dep ⟨κ,card,_⟩ := ZF.ordinalCardinal_existsUnique Z I (type.isOrdinal Z I well)
  have h : M.Equinumerous I A V := ⟨e,bij⟩
  exact ⟨κ,card.1,card.2.trans Z I ((h.trans Z I (type.equinumerous Z I well)).symm Z I)⟩

end YesMetaZFC.SetTheory.ZFC
