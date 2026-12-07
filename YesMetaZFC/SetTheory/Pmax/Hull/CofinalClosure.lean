import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

/-! # 遗传片段对小于共尾度的实际集合及函数封闭 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 共尾度界住实际序数选择图的值域，再用同一个无限基数控制整族的并。 -/
private theorem mh_cofinal_union_l {ω θ cf μ A U : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (μθ : M.mem μ θ) (μc : M.mem μ cf)
    (size : M.CardinalLessOrEqual I A μ) (un : M.IsUnionOf U A)
    (rows : ∀ T, M.mem T A → ∃ ξ, M.mem ξ θ ∧ M.CardinalLessOrEqual I T ξ) :
    ∃ ν, M.mem ν θ ∧ M.CardinalLessOrEqual I U ν := by
  obtain_dep ⟨_,cof⟩ := hc.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => θ⟩
  let φ : BinarySchema 0 := {code := closedₛ Formula.cardinalLessOrEqual kpair_convention_l (.bound 1) .newest}
  have read T ξ : φ.denote ρ T ξ ↔ M.CardinalLessOrEqual I T ξ :=
    readₛ Formula.satisfies_cardinalLessOrEqual_iff I Z.1 ..
  obtain_dep ⟨f,fn,graph⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := A) (Y := θ)
    (fun T h => (rows T h).imp fun _ h => ⟨h.1,(read ..).mpr h.2⟩)
  obtain_dep ⟨R,rg⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fr : M.IsSetFunctionFromTo I f A R := ⟨fn.1,fn.2.1,fun T tA => by
    obtain_dep ⟨ξ,_,tξ⟩ := fn.2.2 T tA
    exact ⟨ξ,(rg ξ).mpr ⟨T,tξ⟩,tξ⟩⟩
  have rμ := ZF.ordinal_image_bound_l I Z (lim.1.mem μθ) size fr
    (fun x hx => ((rg x).mp hx).imp fun _ h => ⟨fn.input_mem_of_pairMember h,h⟩)
  have rθ : M.MemberSubset R θ := fun x hx => ((rg x).mp hx).elim fun _ h => fn.output_mem_of_pairMember h
  obtain_dep ⟨β,βθ,ub⟩ := (ZF.small_subset_bounded_l I Z hc rθ μc rμ).exists_bound
  obtain_dep ⟨ν,νθ,inf,μν,βν⟩ := ZF.common_cardinal_l I Z lim.1 wθ μθ βθ
  obtain_dep ⟨j,ji⟩ := μν
  obtain_dep ⟨g,gi⟩ := size
  have aν := ZF.exists_compositionInjection Z I gi ji
  refine ⟨ν,νθ,ZFC.infinite_union_l I CM hw inf aν un (fun T ta => ?_)⟩
  obtain_dep ⟨ξ,_,tξ⟩ := fn.2.2 T ta
  have sub : M.MemberSubset ξ β := (ub ξ ((rg ξ).mpr ⟨T,tξ⟩)).elim
    (fun h => h ▸ fun _ h => h) (fun h => (lim.1.mem βθ).transitive.memberSubset h)
  obtain_dep ⟨g,gi⟩ := (read ..).mp (graph T ξ tξ)
  obtain_dep ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨k,ki⟩ := βν
  obtain_dep ⟨h,hi⟩ := ZF.exists_compositionInjection Z I gi ji
  exact ZF.exists_compositionInjection Z I hi ki

/-- 少于共尾度的节点族属于原遗传片段，节点传递闭包共用一个大小预算。 -/
theorem mh_cofinal_hmem_l {ω θ cf μ K A : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (μθ : M.mem μ θ) (μc : M.mem μ cf)
    (hK : H_d I θ K) (sub : M.MemberSubset A K) (size : M.CardinalLessOrEqual I A μ) : M.mem A K := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => A⟩
  let φ : BinarySchema 0 := {code := closedₛ tc_m (.bound 1) .newest}
  have read a T : φ.denote ρ a T ↔ Tc_d a T := readₛ tc_sat_l ..
  have row a : ∃ T, φ.denote ρ a T := (ZF.tc_exists_l I Z a).imp fun _ h => (read ..).mpr h
  have uniq a T U (t : φ.denote ρ a T) (u : φ.denote ρ a U) : T = U :=
    tc_unique_l Z.1 ((read ..).mp t) ((read ..).mp u)
  obtain_dep ⟨C,rc⟩ := ZF.exists_functionalImage Z φ ρ A (fun a _ => row a) uniq
  obtain_dep ⟨f,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := C)
    (fun a _ => row a) (fun a _ => uniq a) (fun a T h u => (rc T).mpr ⟨a,h,u⟩)
  have cμ := ZF.ordinal_image_bound_l I Z (hc.hasCofinalSequence.elim fun _ c => c.1.1.mem μθ) size fn
    (fun T tC => ((rc T).mp tC).imp fun a h => ⟨h.1,(graph a T).mpr h⟩)
  obtain_dep ⟨U,un⟩ := KP.exists_union (ZF.modelsKP Z) C
  have tr : M.TransitiveSet U := fun x hx y hy => by
    obtain_dep ⟨T,tC,xt⟩ := (un x).mp hx
    obtain_dep ⟨a,_,t⟩ := (rc T).mp tC
    exact (un y).mpr ⟨T,tC,((read ..).mp t).1 x xt y hy⟩
  obtain_dep ⟨ν,νθ,uν⟩ := mh_cofinal_union_l CM hw hc wθ μθ μc cμ un (fun T tC => by
    obtain_dep ⟨a,ha,t⟩ := (rc T).mp tC
    obtain_dep ⟨V,ν,v,νθ,size⟩ := (hK a).mp (sub a ha)
    exact ⟨ν,νθ,(tc_unique_l Z.1 v ((read ..).mp t)) ▸ size⟩)
  have aU : M.MemberSubset A U := fun a ha => by
    obtain_dep ⟨T,t⟩ := row a
    exact (un a).mpr ⟨T,(rc T).mpr ⟨a,ha,t⟩,((read ..).mp t).2.1⟩
  obtain_dep ⟨_,cof⟩ := hc.hasCofinalSequence
  exact (hK A).mpr (ZF.hmem_of_subset_l I Z cof.1 tr aU νθ uν)

/-- 迭代所用的有界长列连同其实际函数图属于原片段。 -/
theorem mh_cofinal_function_l {ω θ cf μ K D f : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (μθ : M.mem μ θ) (μc : M.mem μ cf)
    (hK : H_d I θ K) (dK : M.mem D K) (small : M.CardinalLessOrEqual I D μ)
    (fn : M.IsSetFunctionFromTo I f D K) : M.mem f K := by
  obtain_dep ⟨_,cof⟩ := hc.hasCofinalSequence
  obtain_dep ⟨A,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fa : M.IsSetFunctionFromTo I f D A := ⟨fn.1,fn.2.1,fun x hx => by
    obtain_dep ⟨a,_,xa⟩ := fn.2.2 x hx
    exact ⟨a,(range a).mpr ⟨x,xa⟩,xa⟩⟩
  have aμ := ZF.ordinal_image_bound_l I Z (cof.1.1.mem μθ) small fa
    (fun a ha => ((range a).mp ha).imp fun _ h => ⟨fn.input_mem_of_pairMember h,h⟩)
  have aK := mh_cofinal_hmem_l CM hw hc wθ μθ μc hK
    (fun a ha => ((range a).mp ha).elim fun _ h => fn.output_mem_of_pairMember h) aμ
  obtain_dep ⟨P,pr⟩ := ZF.exists_cartesianProduct Z I D A
  have pK := ZF.h_product_limit_l Z hw cof.1 wθ hK dK aK pr
  exact ZF.h_subsets_l I Z cof.1 hK pK f (fun p hp => (pr p).mpr ((fn0_of_function_l (ZF.modelsKP Z) fa).1 p hp))

end YesMetaZFC.SetTheory.Pmax
