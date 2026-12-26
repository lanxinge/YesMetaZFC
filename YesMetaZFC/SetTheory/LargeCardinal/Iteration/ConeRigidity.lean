import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 同枝传递极限及其投影的唯一性 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g P i x a b r A V h H : M.Domain}
variable {p u α B L Q T W G C z v q y : M.Domain}
variable {P' W' Y' d' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (branch : It_branch_d α T B)
include Z hw diag branch

/-- 每个传递覆盖锥都是给定原始直极限的传递坍塌。满射性只用锥的覆盖。 -/
theoremₛ It_cone_d.collapse_l (sys : It_system_d B L Q G A p H R)
    (elem : Di_elementary_d I ω L A p H R) (lim : Di_limit_d A p H R q C V)
    (model : Smdl_d I c C V)
    (cone : It_cone_d I ω B Q G d Y W P) (my : Smem_d I d Y W) (ty : M.TransitiveSet Y) :
    ∃ e, Wc_iso_d C V Y e ∧ ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P →
      Rd_entry_d a z q → Rd_entry_d x y f → Rd_entry_d z y e := by
  haveₛ⟨e,map,law⟩ := it_embedding_factor_l Z hw diag branch.subset sys elem lim model cone.toIt_embedding_d
  refine ⟨e,⟨ty,fn0_of_function_l k map.1.1,?_,fun _ _ _ _ _ _ => map.1.2 _ _ _,?_⟩,law⟩
  · intro y yy
    haveₛ⟨i,f,x,leg,xy⟩ := cone.cover y yy
    have ib := (cone.domain i).mpr ⟨f,leg⟩
    haveₛ⟨b,X,S,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
    have xx := (cone.elementary _ _ _ _ _ leg ic mx).1.1.input_mem_of_pairMember xy
    haveₛ⟨a,pair⟩ := I.total i x
    have aa := (sys.tags.nodes a).mpr ⟨i,x,ib,pair,b,X,S,ic,mx.1,xx⟩
    chaseₛ [lim.projection] at a as ⟨z,zc,az⟩
    exact ⟨z,zc,law _ _ _ _ _ _ pair leg az xy⟩
  intro a _ b _ x xx y yy ax by'
  exact (map.relation_l I Z hw model my.1 ax by').trans
    ((my.2 _ _).trans ⟨fun h => h.2.2,fun h => ⟨xx,yy,h⟩⟩)

/-- 同一枝上的两个传递覆盖锥有相同的载体，逐站投影也相同。
不要求先选定原始直极限、商类代表或根站。 -/
theoremₛ It_cone_d.rigidity_l
    (one : It_cone_d I ω B Q G d Y W P) (two : It_cone_d I ω B Q G d' Y' W' P')
    (my : Smem_d I d Y W) (ty : M.TransitiveSet Y)
    (my' : Smem_d I d' Y' W') (ty' : M.TransitiveSet Y') :
    Y = Y' ∧ P = P' := by
  haveₛ⟨y,yy⟩ := my.1.2.1
  haveₛ⟨r,h,_,leg,_⟩ := one.cover y yy
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,sys,elem,lim,model⟩ :=
    it_branch_data_l Z hw diag branch ⟨r,(one.domain r).mpr ⟨h,leg⟩⟩
  haveₛ⟨_,iso,law⟩ := one.collapse_l Z hw diag branch sys elem lim model my ty
  haveₛ⟨_,iso',law'⟩ := two.collapse_l Z hw diag branch sys elem lim model my' ty'
  obtain rfl := iso.graph_unique_l Z iso'
  have same i f g (fi : Rd_entry_d i f P) (gi : Rd_entry_d i g P') : f = g := by
    have ib := (one.domain i).mpr ⟨f,fi⟩
    haveₛ⟨b,X,S,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
    have left := (one.elementary _ _ _ _ _ fi ic mx).1.1
    have right := (two.elementary _ _ _ _ _ gi ic mx).1.1
    apply (fn0_of_function_l k left).ext_l Z.1 (fn0_of_function_l k right)
    intro x xx
    haveₛ⟨a,pair⟩ := I.total i x
    have aa := (sys.tags.nodes a).mpr ⟨i,x,ib,pair,b,X,S,ic,mx.1,xx⟩
    chaseₛ [left] at x as ⟨u,_,xu⟩
    chaseₛ [right] at x as ⟨v,_,xv⟩
    chaseₛ [lim.projection] at a as ⟨z,_,az⟩
    have eq := (fn0_function_l k iso.function).1.2 _ _ _
      (law _ _ _ _ _ _ pair fi az xu) (law' _ _ _ _ _ _ pair gi az xv)
    exact ⟨v,eq ▸ xu,xv⟩
  refine ⟨iso.unique_l Z iso',one.function.1.eq_of_pairMember_iff Z.1 two.function.1 ?_⟩
  intro i f
  constructor
  · intro fi
    haveₛ⟨g,gi⟩ := (two.domain i).mp ((one.domain i).mpr ⟨f,fi⟩)
    exact (same i f g fi gi).symm ▸ gi
  intro fi
  haveₛ⟨g,gi⟩ := (one.domain i).mp ((two.domain i).mpr ⟨f,fi⟩)
  exact same i g f gi fi ▸ gi

end YesMetaZFC.SetTheory.LargeCardinal
