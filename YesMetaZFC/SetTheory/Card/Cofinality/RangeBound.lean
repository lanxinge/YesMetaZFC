import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.Properties.Basic

/-! # 正则基数中小定义域函数的值域界 -/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ord_range_bound_l (Z : M.Models ZF) {κ μ A f : M.Domain}
    (regular : M.IsRegularCardinal I κ) (hμ : M.mem μ κ)
    (small : M.CardinalLessOrEqual I A μ) (fn : M.IsSetFunctionFromTo I f A κ) :
    ∃ β, M.mem β κ ∧ M.IsSetFunctionFromTo I f A β := by
  obtain ⟨B,range⟩ := exists_range_of_setFunction Z I fn.1 fn.2.1
  have onto : M.IsSetFunctionFromTo I f A B := ⟨fn.1,fn.2.1,fun a ha =>
    (fn.2.2 a ha).imp fun x hx => ⟨(range x).mpr ⟨a,hx.2⟩,hx.2⟩⟩
  have size := ordinal_image_bound_l I Z (regular.isCardinal.1.mem hμ) small onto
    (fun x hx => ((range x).mp hx).imp fun a ha => ⟨fn.input_mem_of_pairMember ha,ha⟩)
  obtain_dep ⟨α,hα,bound⟩ := (small_subset_bounded_l I Z regular
    (fun x hx => ((range x).mp hx).elim fun _ edge => fn.output_mem_of_pairMember edge) hμ size).exists_bound
  obtain_dep ⟨β,hβ,ab⟩ := regular.isLimitOrdinal.2.2 α hα
  refine ⟨β,hβ,fn.1,fn.2.1,fun a ha => ?_⟩
  obtain_dep ⟨x,_,edge⟩ := fn.2.2 a ha
  exact ⟨x,(bound x ((range x).mpr ⟨a,edge⟩)).elim (fun eq => eq.symm ▸ ab)
    (fun lt => (regular.isCardinal.1.mem hβ).transitive α ab x lt),edge⟩

end YesMetaZFC.SetTheory.ZF
