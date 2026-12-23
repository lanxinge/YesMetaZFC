import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 两处源模型之间还原可重复枚举的传递集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f i x y a b V n h D p Q T N ρ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {K₁ : M.Domain}
variable (source : Ep_source_d I ω d K N S) (target : Ep_source_d I ω d K₁ X R)
include source target

/-- 用 d 长枚举拉回隶属关系，经有限幂子集一致性传递，再对重复名字作商。
目标不必预先含有传递集或枚举。 -/
theoremₛ Ea_subset_d.presentation_l (sub : Ea_subset_d ω d N X)
    (tv : M.TransitiveSet V) (vn : M.mem V N) (fn : M.mem f N)
    (eval : Fn0_d d V f) (onto : ∀ y, M.mem y V → ∃ i, Rd_entry_d i y f) :
    M.mem V X ∧ M.mem f X := by
  haveₛ⟨c,m⟩ := source.code
  haveₛ⟨b,n⟩ := target.code
  let φ : BinarySchema 2 := {
    code := closedₛ set! (j i V f) ⟪∃ x ∈ V, ∃ y ∈ V,
      ⌜rd_entry0_m⌝ₚ(i,x,f) ∧ ⌜rd_entry0_m⌝ₚ(j,y,f) ∧ x ∈ y⟫ }
  let ρ := envₛ[V,f]
  have sat i j : φ.denote ρ i j ↔ ∃ x, M.mem x V ∧ ∃ y, M.mem y V ∧
      Rd_entry_d i x f ∧ Rd_entry_d j y f ∧ M.mem x y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨Q,qn,shape,read⟩ := sc_relation_source_l Z source.omega source.transitive m source.theory
    φ (by
      simp only [φ,schema_read]
      exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.mem ..))))) ρ (by rowₛ) source.cardinal_mem source.cardinal_mem
  have rel : M.IsSetRelationOn I Q d := ⟨shape,fun i j h => ⟨((read _ _).mp h).1,((read _ _).mp h).2.1⟩⟩
  have qx := sub.relation_l Z source target qn (by
    intro p pq
    haveₛ⟨i,j,tag⟩ := shape p pq
    obtain ⟨id',jd⟩ := rel.2 _ _ ⟨p,tag,pq⟩
    exact ⟨i,id',j,jd,tag⟩)
  refine sc_presentation_l Z target.omega target.transitive n target.theory target.collapse
    target.cardinal_mem qx (target.cardinal_small_l k) rel tv eval
    (fun y yv => (onto _ yv).imp fun _ e => ⟨(eval.bound_l e).1,e⟩) ?_
  intro i j x y ix jy
  rw [read,and_iff_right (eval.bound_l ix).1,and_iff_right (eval.bound_l jy).1,sat]
  refine ⟨?_,fun xy => ⟨x,(eval.bound_l ix).2,y,(eval.bound_l jy).2,ix,jy,xy⟩⟩
  rintro ⟨_,_,_,_,ia,jb,ab⟩
  have unique := (fn0_function_l k eval).1.2
  obtain rfl := unique _ _ _ ix ia
  obtain rfl := unique _ _ _ jy jb
  exact ab

/-- 因此一侧的 d⁺ 低层原样适用于另一侧，不要求两条 Jensen 序列相同。 -/
theoremₛ Ea_agree_d.low_level_l (both : Ea_agree_d ω d N X) (low : Ra_agree_d d V N) :
    Ra_agree_d d V X := by
  refine ⟨low.index,?_,low.small,?_⟩
  · intro x xv
    haveₛ⟨T,f,tv,tt,xt,fv,fn,onto⟩ := low.small _ xv
    have tx := (both.subset_l.presentation_l Z source target tt (low.sub _ tv) (low.sub _ fv) fn onto).1
    exact target.transitive _ tx _ xt
  · intro a ax ad
    have back : Ea_subset_d ω d X N := fun n D y nw sp sub => (both n D y nw sp sub).mpr
    exact low.power _ (back.set_l Z target source ax ad) ad

end YesMetaZFC.SetTheory.LargeCardinal
