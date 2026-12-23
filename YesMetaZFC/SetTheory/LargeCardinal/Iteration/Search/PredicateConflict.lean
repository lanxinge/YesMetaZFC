import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecurringPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CarrierSeparation

/-! # 壳内谓词截面或同一坐标无界反复改变
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f P i x y a δ A n z t h H D p : M.Domain}
variable {u α β E B B' C L Q T W G N O m : M.Domain}

/-- 某坐标被任意晚的节点标记。节点本身无需属于指定分支。 -/
private set_predicate Itv_often_d / itv_often_m (α P x) in M :=
  ⟪∀ t ∈ α, ∃ i ∈ α, t ∈ i ∧ rd_entry0_sat_l(i,x,P)⟫

private theoremₛ itv_often_delta_l {n} (α P x : Term n) : (itv_often_m α P x).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.mem ..) (rd_entry0_delta_l ..)))

/-- 同一对象在枝上任意晚的某站不被标记，下一处正标记仍在树内。 -/
set_predicate Itv_conflict_d / itv_conflict_m (α P B x) in M :=
  ⟪∀ t ∈ α, ∃ i ∈ B, t ∈ i ∧ ¬ rd_entry0_sat_l(i,x,P) ∧
    ∃ j ∈ α, i ∈ j ∧ rd_entry0_sat_l(j,x,P)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (last : It_end_d Z ω α T O G B e Y S H)
include last
local_alias "kp" => ZF.models_kpi_l Z
variable (sel : Itp_selected_parent_d ω α T O G R) (ordered : Itp_length_order_d O R)
    (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
    (ey : M.MemberSubset E Y) (zf : Rd_entry_d z f H) (cf : Ra_cofinal_d Y f)
    (direct : Ra_fin_map_d k X A Y E f)
include sel ordered empty pred ey zf cf direct

/-- 在壳内取所有出现无界多次的标签。它包含末端截面的每一点。
若有多出的点，同一坐标在任意晚的树段上都能读到相反的两个值。 -/
theoremₛ Itv_common_d.conflict_l (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ) (common : Itv_common_d ω T O G R δ C)
    (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
    (an : M.mem α N) (pn : M.mem P N) (cn : M.mem C N) (cut : Ra_cut_d E C D) :
    M.mem D N ∨ ∃ x, M.mem x C ∧ ¬ M.mem x E ∧ Itv_conflict_d α P B x := by
  let L := rt_model_l N ne
  let a : L.Domain := ⟨α,an⟩
  let p : L.Domain := ⟨P,pn⟩
  let u : L.Domain := ⟨C,cn⟩
  let m : L.Domain → M.Domain := Subtype.val
  have inj : Function.Injective m := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtainₛ W,read := ⟪x ∈ u | Itv_often_d(a,p,x)⟫ via₀ l
  have eq x : M.mem x W.val ↔ M.mem x C ∧ Itv_often_d α P x := by
    have same (y : L.Domain) : Itv_often_d a p y ↔ Itv_often_d (m a) (m p) (m y) := by
      transferₛ via m using [itv_often_delta_l]
    constructor
    · intro xw
      haveₛ⟨y,yw,rfl⟩ := (full W x).mp xw
      exact ⟨((read _).mp yw).1,(same y).mp ((read _).mp yw).2⟩
    rintro ⟨xc,h⟩
    exact (read ⟨x,tr _ cn _ xc⟩).mpr ⟨xc,(same _).mpr h⟩
  have late {x t} (xc : M.mem x C) (ta : M.mem t α) :=
    common.label_l CM tree models root lim lx acc last sel ordered empty pred ey zf cf direct
      other diff all xc ta
  by_cases add : ∃ x, M.mem x W.val ∧ ¬ M.mem x E
  · haveₛ⟨x,xw,no⟩ := add
    haveₛ⟨xc,often⟩ := (eq _).mp xw
    refine .inr ⟨x,xc,no,?_⟩
    intro t ta
    haveₛ⟨i,_,ib,ti,_,_,_,tag⟩ := late xc ta
    exact ⟨i,ib,ti,mt tag.mp no,often _ (last.branch.subset _ ib)⟩
  suffices D = W.val from .inl (this.symm ▸ W.property)
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xd
    haveₛ⟨xc,xe⟩ := cut.1 _ xd
    refine (eq x).mpr ⟨xc,?_⟩
    intro t ta
    haveₛ⟨i,_,ib,ti,_,_,_,tag⟩ := late xc ta
    exact ⟨i,last.branch.subset _ ib,ti,tag.mpr xe⟩
  intro xw
  exact cut.2 _ ((eq _).mp xw).1 (Classical.byContradiction fun no => add ⟨x,xw,no⟩)

end YesMetaZFC.SetTheory.LargeCardinal
