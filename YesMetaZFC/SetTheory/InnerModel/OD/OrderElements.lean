import YesMetaZFC.SetTheory.InnerModel.OD.Minimum

/-! # 可定义良序的各项都是序数可定义的

在给定良序中，使用元素在秩坍塌图中的实际序数值作为第三个序数参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {X R x : M.Domain}

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) in
private set_predicate Od_index_d / od_index_m (q r i x) in M using I :=
  ⟪∃ X R, Od_eval_d(q,X) ∧ Od_eval_d(r,R) ∧ x ∈ X ∧
    Formula.satisfies_isWellOrderCollapseValue_iff(R,X,x,i)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ od_order_element_l (cx : Od_d X) (cr : Od_d R)
    (wo : M.IsSetCodedWellOrder I R X) (xx : M.mem x X) : Od_d x := by
  obtain_dep ⟨q,hq⟩ := (od_code_range_l I Z).mp cx
  obtain_dep ⟨r,hr⟩ := (od_code_range_l I Z).mp cr
  obtain_dep ⟨a,type,_⟩ := ZF.wellOrderType_existsUnique Z I wo
  have oa := type.isOrdinal Z I wo
  obtain_dep ⟨f,col,ran⟩ := type
  obtain_dep ⟨i,xi⟩ := (col.2.1 x).mp xx
  have oi := oa.mem ((ran i).mpr ⟨x,xi⟩)
  let φ : UnarySchema 3 := ⟨closedₛ od_index_m (𝒞 := kpair_convention_l)
    (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases q (Fin.cases r (fun _ => i)),fun _ => x⟩
  have sat y : φ.denote ρ y ↔ Od_index_d I q r i y := readₛ od_index_sat_l I Z.1 ..
  refine od_of_unique_l Z φ ρ (Fin.cases (od_eval_ordinal_l I Z hq)
    (Fin.cases (od_eval_ordinal_l I Z hr) (fun _ => oi))) (fun y => (sat y).trans ⟨?_,?_⟩)
  · rintro ⟨Y,S,hy,hs,yy,atY⟩
    obtain rfl := od_eval_unique_l I Z hy hq
    obtain rfl := od_eval_unique_l I Z hs hr
    obtain_dep ⟨j,yj⟩ := (col.2.1 y).mp yy
    obtain_dep ⟨_,_,un⟩ := ZF.wellOrderCollapseValue_existsUnique Z I wo y yy
    have eq := (un j (col.collapseValue_of_pairMember Z I wo yy yj)).trans (un i atY).symm
    subst j
    exact col.isSetInjective Z I wo y x i yj xi
  · rintro rfl
    exact ⟨X,R,hq,hr,xx,col.collapseValue_of_pairMember Z I wo xx xi⟩

end YesMetaZFC.SetTheory.InnerModel
