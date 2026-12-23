import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleLimit

/-! # 以任意可见传递集指定分支搜索
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j f g i x y a b r A V z h D F q α : M.Domain}
variable {B C s T U W G π O K m : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 在已经识别的可见部分上取任意传递子集，可直接限制原坍塌图。
名字仍按原分支的同一商投影读取。 -/
theoremₛ Itv_segment_d.restrict_l (seg : Itv_segment_d C S V Y f) (tw : M.TransitiveSet W)
    (sub : M.MemberSubset W Y) : ∃ U g, Itv_segment_d C S U W g ∧
      ∀ x a, Rd_entry_d x a g ↔ Rd_entry_d x a f ∧ M.mem a W := by
  have iso := seg.iso
  obtainₛ U,cut := ⟪x ∈ V | ∃ a ∈ W, rd_entry0_sat_l(x,a,f)⟫ via₀ k
  have part : M.MemberSubset U V := fun _ h => ((cut _).mp h).1
  obtainₛ g,res := ⟪f ↾ U⟫ using I
  have fn := (fn0_function_l k iso.function).1
  have read x a : Rd_entry_d x a g ↔ Rd_entry_d x a f ∧ M.mem a W := by
    refine (res.2 x a).trans ⟨?_,fun h => ⟨(cut x).mpr
      ⟨(iso.function.bound_l h.1).1,a,h.2,h.1⟩,h.1⟩⟩
    rintro ⟨xu,xa⟩
    haveₛ⟨_,b,bw,xb⟩ := (cut _).mp xu
    exact ⟨xa,fn.2 x b a xb xa ▸ bw⟩
  have fg := (fn0_of_function_l k (res.isSetFunctionFromTo (fn0_function_l k iso.function) part)).retarget_l
    (C := W) fun _ _ h => ((read _ _).mp h).2
  refine ⟨U,g,⟨fun _ h => seg.sub _ (part _ h),?_,tw,fg,?_,?_,?_⟩,read⟩
  · intro x y xy yu
    haveₛ⟨yv,b,bw,yb⟩ := (cut y).mp yu
    have xv := seg.down xy yv
    haveₛ⟨a,ay,xa⟩ := iso.function.2.1 _ xv
    have ab := (iso.member _ xv _ yv _ ay _ (sub _ bw) xa yb).mp xy
    exact (cut x).mpr ⟨xv,a,tw _ bw _ ab,xa⟩
  · intro a aw
    haveₛ⟨x,xv,xa⟩ := iso.onto _ (sub _ aw)
    exact ⟨x,(cut x).mpr ⟨xv,a,aw,xa⟩,(read _ _).mpr ⟨xa,aw⟩⟩
  · intro x xu y yu a aw xa ya
    exact iso.injective _ (part _ xu) _ (part _ yu) _ (sub _ aw)
      ((read _ _).mp xa).1 ((read _ _).mp ya).1
  intro x xu y yu a aw b bw xa yb
  exact iso.member _ (part _ xu) _ (part _ yu) _ (sub _ aw) _ (sub _ bw)
    ((read _ _).mp xa).1 ((read _ _).mp yb).1

/-- 全树作为搜索范围。只要求商中出现指定的传递集，四个额外标记都取空集。 -/
theoremₛ Itv_branch_d.target_l (graph : It_diagram_d I ω α T O G) (branch : It_branch_d α T B)
    (view : Itv_branch_d T O G B Y q f) (tw : M.TransitiveSet W) (sub : M.MemberSubset W Y)
    (zero : ∀ x, ¬ M.mem x z) (A : M.Domain) : Itb_match_d α T α O G A W z z z z B := by
  haveₛ⟨K,X,π,F,r,C,S,V,ord,sys,lim,seg⟩ := view
  haveₛ⟨U,g,part,_⟩ := seg.restrict_l Z tw sub
  have cut : Itb_cut_d T α B B K := ⟨fun i => ⟨fun ib => ⟨branch.subset _ ib,ib⟩,And.right⟩,ord⟩
  refine ⟨branch,B,K,X,π,F,r,q,C,S,U,g,cut,sys,?_,lim,part.sub,part.down,part.iso,?_,?_,?_⟩
  · intro i ia
    haveₛ⟨j,jb,le⟩ := branch.cofinal _ ia
    haveₛ⟨c,jc⟩ := (graph.model_domain _).mp (branch.subset _ jb)
    haveₛ⟨D,R,m⟩ := graph.models _ _ jc
    haveₛ⟨x,xd⟩ := m.2.1
    haveₛ⟨s,tag⟩ := I.total j x
    have sx := (sys.tags.nodes _).mpr ⟨j,x,jb,tag,c,D,R,jc,m.1,xd⟩
    exact ⟨s,j,(sys.tags.index _ _ _ tag).mpr sx,le⟩
  · exact fun {_ _ _} _ _ => iff_of_false (zero _) (zero _)
  · exact fun {_ _} _ h => (zero _ h).elim
  exact fun {_ _} _ _ ⟨_,_,h⟩ => (zero _ h).elim

end YesMetaZFC.SetTheory.LargeCardinal
