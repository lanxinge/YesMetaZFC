import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundSlot

/-! # 后继序数界下任意长度的赋值重排
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω i x y a b n z t u m s ξ ζ y' K z' l : M.Domain}

variable (k : M.Models KP) in
set_predicate Rsu_seq_d / rsu_seq_m (ω ξ ζ n s t) in M using k,k.1 :=
  ⟪fn0_sat_l(n,ζ,s) ∧ fn0_sat_l(n,ξ,t) ∧
    ∀ i ∈ n, ∀ x ∈ ζ, rd_entry0_sat_l(i,x,s) →
      ∃ y ∈ ξ, rd_entry0_sat_l(i,y,t) ∧ Rsu_slot_d(ω,ξ,x,y)⟫

theoremₛ rsu_seq_delta_l {l} (ω ξ ζ n s t : Term l) :
    (rsu_seq_m ω ξ ζ n s t).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rsu_slot_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

/-- 坐标单射作用于整张函数图，无须外部枚举其定义域。 -/
theoremₛ rsu_seq_l (wk : M.MemberSubset ω ξ) (next : M.SuccessorOf ζ ξ)
    (fn : M.IsSetFunctionFromTo I s n ζ) : ∃ t, Rsu_seq_d ω ξ ζ n s t := by
  obtainₛ (point) t,tf,read := ⟪i ∈ n ↦ y ∈ ξ |
    ∃ x ∈ ζ, rd_entry0_sat_l(i,x,s) ∧ Rsu_slot_d(ω,ξ,x,y)⟫ using I
  case value =>
    intro i hi
    haveₛ⟨x,xz,ix⟩ := fn.2.2 i hi
    haveₛ⟨y,yi,code,one⟩ := rsu_slot_l Z hw wk next xz
    refine ⟨y,yi,⟨x,xz,ix,code⟩,?_⟩
    rintro z ⟨_,_,it,other⟩
    obtain rfl := fn.1.2 _ _ _ ix it
    exact one z other
  refine ⟨t,fn0_of_function_l k fn,fn0_of_function_l k tf,fun i hi x xz ix => ?_⟩
  haveₛ⟨y,yi,code,_⟩ := rsu_slot_l Z hw wk next xz
  exact ⟨y,yi,(read i y).mpr ⟨hi,x,xz,ix,code⟩,code⟩

theoremₛ Rsu_seq_d.injective_l (a : Rsu_seq_d ω ξ ζ n s t) (b : Rsu_seq_d ω ξ ζ m u t) :
    s = u := by
  obtain rfl := a.2.1.domain_eq_l Z.1 b.2.1
  have fs := fn0_function_l k a.1
  have fu := fn0_function_l k b.1
  have eq {i x y} (ix : Rd_entry_d i x s) (iy : Rd_entry_d i y u) : x = y := by
    haveₛ⟨y',_,il,code⟩ := a.2.2 i (a.1.bound_l ix).1 x (a.1.bound_l ix).2 ix
    haveₛ⟨z',_,ir,other⟩ := b.2.2 i (b.1.bound_l iy).1 y (b.1.bound_l iy).2 iy
    obtain rfl := (fn0_function_l k a.2.1).1.2 _ _ _ il ir
    exact code.injective_l Z hw other
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fs.1.1 fu.1.1
  intro i x
  constructor
  · intro ix
    haveₛ⟨_,_,iy⟩ := fu.2.2 _ (fs.input_mem_of_pairMember ix)
    exact (eq ix iy).symm ▸ iy
  intro ix
  haveₛ⟨_,_,iy⟩ := fs.2.2 _ (fu.input_mem_of_pairMember ix)
  exact eq iy ix ▸ iy

end YesMetaZFC.SetTheory.InnerModel
