import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleTarget

/-! # 良基分支在原极限系统上的统一呈示
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g i x y r z h H F q u v w α : M.Domain}
variable {B C Q s T c' U G S₀ π O K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 保存同一良基枝的原商、传递坍塌和极限图。短枝从图上读指定的参数，
高枝只需在坍塌中截出一个传递集。 -/
structure It_end_d (Z : M.Models ZF) (ω α T O G B e Y S H : M.Domain) : Prop where
  branch : It_branch_d α T B
  cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B O G e Y S H
  source : It_source_d Z ω e
  model : Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y S
  transitive : M.TransitiveSet Y
  data : ∃ K U π F r q C R f w,
    (∀ i j, Rd_entry_d i j K ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
    It_system_d B K O G U π F r ∧ Di_limit_d U π F r q C R ∧ Wc_iso_d C R Y f ∧
    (∀ s y, Rd_entry_d s y w ↔ M.mem s U ∧ ∃ u, Rd_entry_d s u q ∧ Rd_entry_d u y f) ∧
    ∀ i g, Rd_entry_d i g H ↔ M.mem i B ∧ It_project_d w i g

theoremₛ It_wf_branch_d.end_l (tree : It_tree_d Z ω c α T O G R) (root : Smdl_d I c X Q)
    (wf : It_wf_branch_d Z ω α T O G B) : ∃ e Y S H, It_end_d Z ω α T O G B e Y S H := by
  haveₛ⟨branch,K,U,π,F,r,q,c',C,S₀,ord,full,elem,limit,raw,well⟩ := wf
  haveₛ⟨z,zero,_⟩ := tree.omega.1.1
  have zc := tree.root z zero
  haveₛ⟨i,ib,_⟩ := branch.cofinal _ ((tree.diagram.model_domain _).mpr ⟨c,zc⟩)
  have zb := branch.down _ _ (tree.diagram.order.root_l Z zero _ (branch.subset _ ib)) ib
  haveₛ⟨e,Y,S,H,f,w,cone,src,my,ty,_,bij,collapse,_,read,legs⟩ :=
    it_limit_model_l Z tree.diagram branch.subset full elem limit raw well zb zc root (tree.sources _ _ zc)
  refine ⟨e,Y,S,H,branch,cone,src,my,ty,K,U,π,F,r,q,C,S₀,f,w,ord,full,limit,?_,read,legs⟩
  refine ⟨ty,fn0_of_function_l k bij.1.1,bij.2,fun _ _ _ _ _ _ => bij.1.2 _ _ _,?_⟩
  intro x _ y _ u uy v vy xu yv
  exact (collapse.relation_l I Z tree.omega raw my.1 xu yv).trans
    ((my.2 _ _).trans ((and_iff_right uy).trans (and_iff_right vy)))

theoremₛ It_end_d.visible_l (last : It_end_d Z ω α T O G B e Y S H) :
    ∃ q f, Itv_branch_d T O G B Y q f := by
  haveₛ⟨K,U,π,F,r,q,C,R,f,_,ord,sys,lim,iso,_⟩ := last.data
  exact ⟨q,f,K,U,π,F,r,C,R,C,ord,sys,lim,fun _ h => h,fun {_ _} xy _ => (lim.bounded _ _ xy).1,iso⟩

end YesMetaZFC.SetTheory.LargeCardinal
