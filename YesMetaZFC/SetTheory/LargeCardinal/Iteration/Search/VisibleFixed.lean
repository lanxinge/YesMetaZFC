import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleValues

/-! # 任意向下闭初段中的低坐标固定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j f i x y a b V t h D q w α E B T : M.Domain}
variable {W G O : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (graph : It_diagram_d I ω α T O G) (view : Itv_branch_d T O G B Y q f)
include graph view

theoremₛ Itv_branch_d.along_l (ib : M.mem i B) (jb : M.mem j B)
    (edge : It_map_d G i j h) (xy : Rd_entry_d x y h) :
    Itv_value_d q f i x a ↔ Itv_value_d q f j y a := by
  obtain ⟨ia,ja⟩ := graph.order.bound _ _ (graph.map_bound_l Z edge)
  haveₛ⟨c,V,R,ic,mv⟩ := graph.model_l Z ia
  haveₛ⟨b,W,S,jb',mw⟩ := graph.model_l Z ja
  have fn := (graph.elementary _ _ _ _ _ _ _ _ _ edge ic jb' mv mw).1.1
  exact view.move_l k ib jb ⟨c,V,R,ic,mv.1,fn.input_mem_of_pairMember xy⟩
    ⟨b,W,S,jb',mw.1,fn.output_mem_of_pairMember xy⟩ ⟨h,edge,xy⟩

variable (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include models

/-- 代表的目标值的所有成员都已在该站逐点认回时，它们的集合也认回。 -/
theoremₛ Itv_branch_d.identify_l (wx : Itv_value_d q f j w x)
    (low : ∀ y, M.mem y x → Itv_value_d q f j y y) : w = x := by
  haveₛ⟨b,_,_,jb',_⟩ := (view.at_l wx).2.1
  haveₛ⟨W,S,mw,tw⟩ := models _ _ jb'
  haveₛ⟨_,family⟩ := graph.family_l Z
  have ww := (ep_at_read_l family jb' mw.1.1).mp (view.at_l wx).2.1
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro yw
    have wy := tw _ ww _ yw
    have rel := (ep_rel_read_l family jb' mw.1.1).mpr ((mw.2 _ _).mpr ⟨wy,ww,yw⟩)
    haveₛ⟨a,ya,ax⟩ := view.down_l k wx ⟨b,W,S,jb',mw.1.1,wy⟩ rel
    exact (view.inject_l ya (low _ ax)).symm ▸ ax
  · intro yx
    have rel := (view.member_l (low y yx) wx).mpr yx
    exact ((mw.2 _ _).mp ((ep_rel_read_l family jb' mw.1.1).mp rel)).2.2

/-- 即使只识别了一个向下闭初段，后续箭头固定的传递集在这个初段里仍逐点固定。
取最小反例 x，将 x 在初段中的一个代表送到晚站，证明其成员恰为 x 的成员。 -/
theoremₛ Itv_branch_d.fixed_l (ib : M.mem i B) (tr : M.TransitiveSet E)
    (sub : M.MemberSubset E Y)
    (fix : ∀ ⦃j h⦄, M.mem j B → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h) :
    ∀ x, M.mem x E → Itv_value_d q f i x x := by
  letₛ D := ⟪x ∈ E | ¬ Itv_value_d(q,f,i,x,x)⟫ with cut
  intro t te
  apply Classical.byContradiction
  intro no
  haveₛ⟨x,xd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨t,(cut t).mpr ⟨te,no⟩⟩
  obtain ⟨xe,bad⟩ := (cut _).mp xd
  haveₛ⟨j,w,jb,ij,wx⟩ := view.later_l ib (sub _ xe)
  haveₛ⟨h,edge⟩ := graph.map_l Z ij
  have move {y} (ye : M.mem y E) := view.along_l Z graph (a := y) ib jb edge (fix jb edge y ye)
  have low y (yx : M.mem y x) : Itv_value_d q f j y y :=
    (move (tr _ xe _ yx)).mp (Classical.byContradiction fun miss =>
      min _ ((cut y).mpr ⟨tr _ xe _ yx,miss⟩) yx)
  have eq := view.identify_l Z graph models wx low
  exact bad ((move xe).mpr (eq ▸ wx))

/-- 若 E 在从 i 出发的后续箭头下逐点不动，只要 x ∈ E 有坍塌值，
这个值就必定是 x。可见部分不必包含 E 的其余各点。 -/
theoremₛ Itv_branch_d.fixed_value_l (tr : M.TransitiveSet E)
    (fix : ∀ ⦃j h⦄, M.mem j B → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
    (xe : M.mem x E) (xa : Itv_value_d q f i x a) : x = a := by
  letₛ D := ⟪t ∈ E | ∃ y, Itv_value_d(q,f,i,t,y) ∧ t ≠ y⟫ with read
  apply Classical.byContradiction
  intro ne
  haveₛ⟨t,td,min⟩ := KP.mem_minimal_exists_d k (set := D)
    ⟨x,(read x).mpr ⟨xe,a,xa,ne⟩⟩
  haveₛ⟨te,y,ty,ne⟩ := (read _).mp td
  have low u b (ut : M.mem u t) (ub : Itv_value_d q f i u b) : u = b :=
    Classical.byContradiction fun h => min _ ((read _).mpr ⟨tr _ te _ ut,b,ub,h⟩) ut
  obtain ⟨ib,at',yy⟩ := view.at_l ty
  haveₛ⟨c,_,_,ic,_⟩ := at'
  haveₛ⟨V,R,mv,tv⟩ := models _ _ ic
  haveₛ⟨_,family⟩ := graph.family_l Z
  have vt := (ep_at_read_l family ic mv.1.1).mp (view.at_l ty).2.1
  apply ne
  apply Z.1.eq_of_same_members
  intro u
  constructor
  · intro ut
    have vu := tv _ vt _ ut
    have rel := (ep_rel_read_l family ic mv.1.1).mpr ((mv.2 _ _).mpr ⟨vu,vt,ut⟩)
    haveₛ⟨b,ub,by'⟩ := view.down_l k ty ⟨c,V,R,ic,mv.1.1,vu⟩ rel
    exact (low _ _ ut ub).symm ▸ by'
  intro uy
  have trans : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,seg⟩ := view
    exact seg.iso.transitive
  haveₛ⟨j,v,jb,ij,vu⟩ := view.later_l ib (trans _ yy _ uy)
  haveₛ⟨h,edge⟩ := graph.map_l Z ij
  have ty' := (view.along_l Z graph ib jb edge (fix jb edge _ te)).mp ty
  haveₛ⟨b,_,_,jb',_⟩ := (view.at_l vu).2.1
  haveₛ⟨_,_,mw,_⟩ := models _ _ jb'
  have rel := (view.member_l vu ty').mpr uy
  have vt' := ((mw.2 _ _).mp ((ep_rel_read_l family jb' mw.1.1).mp rel)).2.2
  have here := (view.along_l Z graph ib jb edge (fix jb edge _ (tr _ te _ vt'))).mpr vu
  exact low _ _ vt' here ▸ vt'

/-- 比较一个可见代表及其值时，只要求被测点及其传递闭包由后续箭头固定。 -/
theoremₛ Itv_branch_d.compare_l (tr : M.TransitiveSet E)
    (fix : ∀ ⦃j h⦄, M.mem j B → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
    (xa : Itv_value_d q f i x a) (te : M.mem t E) :
    M.mem t x ↔ M.mem t a := by
  obtain ⟨ib,at',ay⟩ := view.at_l xa
  haveₛ⟨c,_,_,ic,_⟩ := at'
  haveₛ⟨V,R,mv,tv⟩ := models _ _ ic
  haveₛ⟨_,family⟩ := graph.family_l Z
  have xv := (ep_at_read_l family ic mv.1.1).mp (view.at_l xa).2.1
  constructor
  · intro tx
    have vt := tv _ xv _ tx
    have rel := (ep_rel_read_l family ic mv.1.1).mpr ((mv.2 _ _).mpr ⟨vt,xv,tx⟩)
    haveₛ⟨b,tb,ba⟩ := view.down_l k xa ⟨c,V,R,ic,mv.1.1,vt⟩ rel
    exact (view.fixed_value_l Z graph models tr fix te tb).symm ▸ ba
  intro ta
  have trans : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,seg⟩ := view
    exact seg.iso.transitive
  haveₛ⟨D,cap⟩ := ra_cut_exists_l k Y E
  have read := ra_cut_iff_l.mp cap
  have closed : M.TransitiveSet D := by
    intro v vd u uv
    obtain ⟨ve,vy⟩ := (read _).mp vd
    exact (read _).mpr ⟨tr _ ve _ uv,trans _ vy _ uv⟩
  have tt := view.fixed_l Z graph models ib closed (fun _ h => ((read _).mp h).2)
    (fun {_ _} jb edge y h => fix jb edge y ((read _).mp h).1) t
    ((read _).mpr ⟨te,trans _ ay _ ta⟩)
  exact ((mv.2 _ _).mp ((ep_rel_read_l family ic mv.1.1).mp ((view.member_l tt xa).mpr ta))).2.2

end YesMetaZFC.SetTheory.LargeCardinal
