import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestCollapse

/-! # 有限测度程序生成的壳

第 n 级已经包含所有较低级的图。闭性只量化这一行，不必选择程序的枚举。
壳以一个集合的所有成员为种子，因而既可加一个点，也可加一整列临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P n m F A C S T x y p : M.Domain}

section
variable (k : M.Models KP)

set_predicate Ra_mclosed_d / ra_mclosed_m (W P n C) in M using k,k.1 :=
  ⟪C ⊆ W ∧ rd_closed_sat_l(C) ∧ ∀ F, rd_entry0_sat_l(n,F,P) →
    ∀ x ∈ C, ∀ y, rd_entry0_sat_l(x,y,F) → y ∈ C⟫

set_predicate Ra_mhull_d / ra_mhull_m (W P n S C) in M using k,k.1 :=
  ⟪S ⊆ C ∧ Ra_mclosed_d(W,P,n,C) ∧ ∀ T, S ⊆ T → Ra_mclosed_d(W,P,n,T) → C ⊆ T⟫

end

theoremₛ Ra_mhull_d.mono_l (a : Ra_mhull_d W P n S A) (b : Ra_mhull_d W P n T C)
    (st : M.MemberSubset S T) : M.MemberSubset A C :=
  a.2.2 C (fun x xs => b.1 x (st x xs)) b.2.1

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_measured_m.hull_l (sw : M.MemberSubset S W) : ∃ C, Ra_mhull_d W P n S C := by
  obtainₛ C,read := ⟪x ∈ W | ∀ T, S ⊆ T → Ra_mclosed_d(W,P,n,T) → x ∈ T⟫
  have cw : M.MemberSubset C W := fun x xc => ((read x).mp xc).1
  have least T (st : M.MemberSubset S T) (h : Ra_mclosed_d W P n T) : M.MemberSubset C T :=
    fun x xc => ((read x).mp xc).2 T st h
  refine ⟨C,fun x xs => (read x).mpr ⟨sw x xs,fun _ st _ => st x xs⟩,⟨cw,?_,?_⟩,least⟩
  · intro o a b c ac bc cc y val
    refine (read y).mpr ⟨(t.base_l Z).closed o a b c (cw _ ac) (cw _ bc) (cw _ cc) y val,?_⟩
    intro T st h
    have sub := least T st h
    exact h.2.1 o a b c (sub _ ac) (sub _ bc) (sub _ cc) y val
  · intro F nf x xc y xy
    exact (read y).mpr ⟨((t.bound_l Z nf).bound_l xy).2,fun T st h =>
      h.2.2 F nf x (least T st h x xc) y xy⟩

namespace Ra_mclosed_d
variable (h : Ra_mclosed_d W P n C) (nw : M.mem n ω)
include h nw

theoremₛ lower_l (mf : Rd_entry_d m F P) (low : M.mem m n ∨ m = n)
    (xc : M.mem x C) (xy : Rd_entry_d x y F) : M.mem y C :=
  h.2.2 F (low.elim (t.ops.lift_l mf nw) (fun e => e ▸ mf)) x xc y xy

theoremₛ test_l : Ra_tclosed_d W t.G C := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x xc y xy
  obtain_dep ⟨p,pc,op⟩ := h.2.1.sop_l k 3 xc xc
  obtain_dep ⟨q,qc,tag⟩ := h.2.1.pair_l k pc xc
  have b := t.base_l Z
  have fn := t.base.functions_l.1
  have val := ra_tm_build_l b.trans b.closed (h.1 p pc) (h.1 x xc)
    (fn.output_mem_of_pairMember xy) op (G := t.G) xy
  exact h.2.2 _ (t.eval_l Z nw) q qc y (t.base.unfold_l.2.1.entry_l Z b fn tag val)

theoremₛ skolem_l (wc : M.MemberSubset ω C) : Ra_sw_closed_d k ω t.V W t.L C :=
  (h.test_l Z t nw).skolem_l Z t.omega t.old t.layer t.rank t.order t.model t.base wc

end Ra_mclosed_d
end YesMetaZFC.SetTheory.InnerModel
