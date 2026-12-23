import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.GeneratedStep
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Growth

/-! # 共同节点上两张末端图的首次分歧

一致性先向前驱传递，再用最小反例排除极限步和填充步。
若后继在原像上一致，则必有真实生成元见证新分歧。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d γ f f' g g' P i x y a b δ A V t : M.Domain}
variable {h H D F u v w α w' E B B' J L Q s T W G V' R' O : M.Domain}

section
/-- 分支上存在一张出箭头，移动了不超过 γ 的点。 -/
def Itp_motion_d (J G B j γ : M.Domain) : Prop :=
  ∃ u e x, M.mem u B ∧ M.mem u J ∧ It_map_d G j u e ∧ (M.mem x γ ∨ x = γ) ∧
    ¬ Rd_entry_d x x e

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
include diag maps

theoremₛ Itp_last_d.motion_l (last : Itp_last_d T J O G A Y P Q H B j W E g)
    (ord : M.IsOrdinal γ) (bad : ¬ Rd_entry_d γ γ g) : Itp_motion_d J G B j γ := by
  haveₛ⟨δ,od,succ⟩ := KP.ordinal_successor_l k ord
  apply Classical.byContradiction
  intro no
  apply bad
  refine last.fixed_l k diag maps od.transitive ?_ γ succ.predecessor_mem
  intro u e ub uj ue x xd
  have le := ((succ x).mp xd).imp_right (k.1.eq_of_same_members _ _)
  exact Classical.byContradiction fun miss => no ⟨u,e,x,ub,uj,ue,le,miss⟩

variable (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
include left right
variable (hw : M.IsOmega ω) (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
include hw ty qy

/-- 若旧像相同，则分歧由一个真实生成元见证。其中至少一枝后来动过它或更低的点。 -/
theoremₛ Itp_edge_d.disagreement_l (ii : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B')
    (jj : M.mem j J) (jb : M.mem j B) (jb' : M.mem j B')
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (old : Itp_same_d i w w') (bad : ¬ Itp_same_d j w w') :
    ∃ γ s a b, M.mem γ L ∧ Eg_generator_d ω V h d γ ∧ KPair_d M s j γ ∧
      Rd_entry_d s a w ∧ Rd_entry_d s b w' ∧ a ≠ b ∧
      (Itp_motion_d J G B j γ ∨ Itp_motion_d J G B' j γ) := by
  haveₛ⟨g,first,line⟩ := left.row_l k jj jb step.target
  haveₛ⟨g',second,line'⟩ := right.row_l k jj jb' step.target
  have e := step.action
  have f := (first.elementary_l k diag maps qy).bounded_l k e.target ty
  have f' := (second.elementary_l k diag maps qy).bounded_l k e.target ty
  haveₛ⟨_,crit,_⟩ := e.critical
  apply Classical.byContradiction
  intro no
  apply bad
  suffices eq : g = g' by
    obtain rfl := eq
    balance [left.same_l, fn0_of_function_l, f.inject.1, step.target]
  refine e.hull.generators_agree_l Z hw e.target e.map f f'
    (fun {_ _ _} => old.on_image_l Z left right ii ib ib' step.source step.map e.map line line' f')
    e.length (e.src.transitive _ crit.source) ?_
  intro γ a gl gen ga
  have gw := f.inject.1.input_mem_of_pairMember ga
  haveₛ⟨s,tag⟩ := I.total j γ
  haveₛ⟨b,_,gb⟩ := f'.inject.1.2.2 γ gw
  by_cases eq : a = b
  · exact eq.symm ▸ gb
  apply False.elim
  refine no ⟨γ,s,a,b,gl,gen,tag,(line gw tag _).mp ga,(line' gw tag _).mp gb,eq,?_⟩
  by_cases fixed : Rd_entry_d γ γ g
  · exact .inr (second.motion_l Z diag maps (e.length.mem gl) fun same =>
      eq ((f.inject.1.1.2 _ _ _ ga fixed).trans (f'.inject.1.1.2 _ _ _ same gb)))
  exact .inl (first.motion_l Z diag maps (e.length.mem gl) fixed)

end

section
variable (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
include left right

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

/-- 把较早节点的任意名字送到共同终点。这里无须假定附加谓词的初等性。 -/
theoremₛ Itp_same_d.back_l (diag : Itb_tail_d I α T J O G)
    (jj : M.mem j J) (jb : M.mem j B) (jb' : M.mem j B') (same : Itp_same_d j w w')
    (ij : Rd_entry_d i j T) : Itp_same_d i w w' := by
  intro x s a b tag sa sb
  obtain ⟨ii,_,⟨c,V,R,ic,key,xv⟩,_⟩ := left.name_l sa tag
  haveₛ⟨f,edge⟩ := (diag.edges ii jj).mp ij
  haveₛ⟨d,jd⟩ := (diag.links.model_domain _).mp (diag.sub j jj)
  haveₛ⟨V',R',mx⟩ := diag.links.models i c ic
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mx.1
  haveₛ⟨W,S,my⟩ := diag.links.models j d jd
  haveₛ⟨y,yw,xy⟩ := (fillₛ diag.links.relation via [show Rd_entry_d j d O from jd]).1.1.2.2 _ xv
  haveₛ⟨t,tag'⟩ := I.total j y
  have ay : Ep_at_d O j y := ⟨d,W,S,jd,my.1,yw⟩
  have arrow : It_arrow_d G i j x y := ⟨f,edge,xy⟩
  exact same y t a b tag' (left.arrow_l jj jb ay tag tag' arrow sa)
    (right.arrow_l jj jb' ay tag tag' arrow sb)

end

variable (branch : It_branch_d α T B) (other : It_branch_d α T B')
include branch other

theoremₛ Itp_covered_d.agree_l (k : M.Models KP) (cover : Itp_covered_d T J O G j)
    (old : ∀ ⦃u⦄, M.mem u J → M.mem u j → Rd_entry_d u j T → Itp_same_d u w w') :
    Itp_same_d j w w' := by
  intro y t a b tag ta tb
  obtain ⟨_,jb,ay,_⟩ := left.name_l ta tag
  have jb' := (right.name_l tb tag).2.1
  haveₛ⟨u,x,uj,lt,prev,ax,arrow⟩ := cover y ay
  exact (old uj lt prev).image_l left right k uj (branch.down _ _ prev jb)
    (other.down _ _ prev jb') ax arrow tag ta tb

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : Itb_tail_d I α T J O G)
include diag

theoremₛ Itp_eval_d.first_l (start : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B')
    (initial : Itp_same_d i w w')
    (fail : ∃ j, M.mem j J ∧ M.mem j B ∧ M.mem j B' ∧ ¬ Itp_same_d j w w') :
    ∃ j, M.mem j J ∧ M.mem j B ∧ M.mem j B' ∧ Rd_entry_d i j T ∧ M.mem i j ∧
      ¬ Itp_same_d j w w' ∧ ¬ Itp_covered_d T J O G j ∧
      ∀ ⦃u⦄, M.mem u J → M.mem u j → Rd_entry_d u j T → Itp_same_d u w w' := by
  obtainₛ D,cut := ⟪j ∈ J | j ∈ B ∧ j ∈ B' ∧ ¬ itp_same_sat_l(j,w,w')⟫
  haveₛ⟨v,hv⟩ := fail
  haveₛ⟨j,jd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨v,(cut v).mpr hv⟩
  obtain ⟨jj,jb,jb',bad⟩ := (cut j).mp jd
  have ij := (branch.chain _ _ ib jb).resolve_right fun ji =>
    bad (initial.back_l left right k diag start ib ib' ji)
  have lt := (diag.tree.forward i j ij).resolve_left fun eq => bad (eq ▸ initial)
  have old ⦃u⦄ (uj : M.mem u J) (lt : M.mem u j) (prev : Rd_entry_d u j T) : Itp_same_d u w w' :=
    Classical.byContradiction fun no => min u ((cut u).mpr
      ⟨uj,branch.down _ _ prev jb,other.down _ _ prev jb',no⟩) lt
  exact ⟨j,jj,jb,jb',ij,lt,bad,fun cover => bad (cover.agree_l left right branch other k old),old⟩

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
include left right
variable (branch : It_branch_d α T B) (other : It_branch_d α T B')
include branch other
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
include diag maps ty qy

theoremₛ It_tree_d.disagreement_l (between : Itp_between_d T J i)
    (start : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B')
    (initial : Itp_same_d i w w')
    (fail : ∃ j, M.mem j J ∧ M.mem j B ∧ M.mem j B' ∧ ¬ Itp_same_d j w w') :
    ∃ j u V D W E h d L F γ s a b, M.mem j J ∧ M.mem j B ∧ M.mem j B' ∧
      M.mem u J ∧ Rd_entry_d i u T ∧ Itp_edge_d k ω T O G R P u j V D W E h d L F ∧
      M.mem γ L ∧ Eg_generator_d ω V h d γ ∧ KPair_d M s j γ ∧
      Rd_entry_d s a w ∧ Rd_entry_d s b w' ∧ a ≠ b ∧
      (Itp_motion_d J G B j γ ∨ Itp_motion_d J G B' j γ) := by
  haveₛ⟨j,jj,jb,jb',ij,lt,bad,notOld,old⟩ := left.first_l via [Z, right]
  haveₛ⟨u,V,D,W,E,h,d,L,F,uj,iu,step⟩ := (tree.growth_l CM models P start between jj ij lt).resolve_left notOld
  have edge := (diag.edges uj jj).mpr ⟨h,step.map⟩
  have ub := branch.down _ _ edge jb
  have ub' := other.down _ _ edge jb'
  haveₛ⟨γ,s,a,b,hit⟩ := step.disagreement_l Z diag maps left right tree.omega ty qy
    uj ub ub' jj jb jb' (old uj step.pred.1 edge) bad
  exact ⟨j,u,V,D,W,E,h,d,L,F,γ,s,a,b,jj,jb,jb',uj,iu,step,hit⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
