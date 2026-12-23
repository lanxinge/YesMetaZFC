import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleLimit

/-! # 不要求整个商良基的代表值及其换站
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {Y j f i x y a b r t q u v u' B s T G O : M.Domain}

/-- 分支上节点 i 的名字 x 经商投影和指定的部分坍塌取值 a。 -/
set_predicate Itv_value_d / itv_value_m (q f i x a) in M :=
  ⟪∃ s u, kpair0_sat_l(s,i,x) ∧ rd_entry0_sat_l(s,u,q) ∧ rd_entry0_sat_l(u,a,f)⟫

variable (k : M.Models KP) (view : Itv_branch_d T O G B Y q f)
local_alias "I" => kp_pair_l k
include k view

omit k in
theoremₛ Itv_branch_d.at_l (val : Itv_value_d q f i x a) :
    M.mem i B ∧ Ep_at_d O i x ∧ M.mem a Y := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,seg⟩ := view
  haveₛ⟨s,_,tag,su,ua⟩ := val
  have sx := (lim.projection.bound_l su).1
  exact ⟨(sys.tags.projection.bound_l ((sys.tags.index _ _ _ tag).mpr sx)).2,
    sys.tags.at_l sx tag,(seg.iso.function.bound_l ua).2⟩

/-- 在过渡箭头的两端，名字有指定值的条件完全相同。 -/
theoremₛ Itv_branch_d.move_l (ib : M.mem i B) (jb : M.mem j B)
    (ax : Ep_at_d O i x) (ay : Ep_at_d O j y) (xy : It_arrow_d G i j x y) :
    Itv_value_d q f i x a ↔ Itv_value_d q f j y a := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,_⟩ := view
  haveₛ⟨s,key⟩ := I.total i x
  haveₛ⟨t,tag⟩ := I.total j y
  have sx := (sys.tags.nodes _).mpr ⟨i,x,ib,key,ax⟩
  have tx := (sys.tags.nodes _).mpr ⟨j,y,jb,tag,ay⟩
  haveₛ⟨u,_,su⟩ := lim.projection.2.1 _ sx
  haveₛ⟨v,_,tv⟩ := lim.projection.2.1 _ tx
  obtain rfl := lim.commute_l sys.system ((sys.arrows _ _ _ _ _ _ key tag).mpr ⟨sx,tx,xy⟩) su tv
  have unique := (fn0_function_l k lim.projection).1.2
  constructor
  · rintro ⟨s',u',key',su',ua⟩
    obtain rfl := I.unique key key'
    exact ⟨t,u',tag,unique _ _ _ su su' ▸ tv,ua⟩
  · rintro ⟨t',u',tag',tv',ua⟩
    obtain rfl := I.unique tag tag'
    exact ⟨s,u',key,unique _ _ _ tv tv' ▸ su,ua⟩

omit k in
theoremₛ Itv_branch_d.later_l (ib : M.mem i B) (ay : M.mem a Y) :
    ∃ j y, M.mem j B ∧ Rd_entry_d i j T ∧ Itv_value_d q f j y a := by
  haveₛ⟨_,_,_,_,_,_,_,_,ord,sys,lim,seg⟩ := view
  haveₛ⟨u,uv,ua⟩ := seg.iso.onto _ ay
  haveₛ⟨s,su⟩ := (lim.range _).mp (seg.sub _ uv)
  haveₛ⟨r,rb,sr⟩ := sys.system.index.2.1 _ (lim.projection.bound_l su).1
  haveₛ⟨j,jb,ij,rj⟩ := sys.system.order.directed _ _ ib rb
  haveₛ⟨t,tj,st⟩ := sys.system.total _ _ _ sr rj
  haveₛ⟨y,key,_⟩ := sys.tags.label_l tj
  haveₛ⟨v,_,tv⟩ := lim.projection.2.1 _ (sys.tags.projection.bound_l tj).1
  obtain rfl := lim.commute_l sys.system st su tv
  exact ⟨j,y,jb,((ord _ _).mp ij).2.2,t,u,key,tv,ua⟩

omit k in
theoremₛ Itv_branch_d.inject_l (xa : Itv_value_d q f i x a) (ya : Itv_value_d q f i y a) :
    x = y := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,seg⟩ := view
  haveₛ⟨s,u,key,su,ua⟩ := xa
  haveₛ⟨t,v,tag,tv,va⟩ := ya
  have uv := seg.iso.injective u (seg.iso.function.bound_l ua).1 v (seg.iso.function.bound_l va).1
    a (seg.iso.function.bound_l ua).2 ua va
  have st := (sys.system.eq_at_l ((sys.tags.index _ _ _ key).mpr (lim.projection.bound_l su).1)
    ((sys.tags.index _ _ _ tag).mpr (lim.projection.bound_l tv).1)).mp ((lim.kernel _ _ _ _ su tv).mp uv)
  exact (kpair_injective_l M (st ▸ key) tag).2

omit k in
theoremₛ Itv_branch_d.member_l (xa : Itv_value_d q f i x a) (yb : Itv_value_d q f i y b) :
    Ep_rel_d O i x y ↔ M.mem a b := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,seg⟩ := view
  haveₛ⟨s,u,key,su,ua⟩ := xa
  haveₛ⟨t,v,tag,tv,vb⟩ := yb
  have sx := (lim.projection.bound_l su).1
  have tx := (lim.projection.bound_l tv).1
  have rel := sys.system.rel_at_l ((sys.tags.index _ _ _ key).mpr sx) ((sys.tags.index _ _ _ tag).mpr tx)
    (sys.system.identity _ sx) (sys.system.identity _ tx)
  have row := (sys.tags.relation_l key tag).trans ((and_iff_right sx).trans (and_iff_right tx))
  obtain ⟨uv,ay⟩ := seg.iso.function.bound_l ua
  obtain ⟨vv,by'⟩ := seg.iso.function.bound_l vb
  exact row.symm.trans (rel.symm.trans ((lim.relation _ _ _ _ su tv).symm.trans
    (seg.iso.member u uv v vv a ay b by' ua vb)))

theoremₛ Itv_branch_d.down_l (yb : Itv_value_d q f i y b)
    (ax : Ep_at_d O i x) (xy : Ep_rel_d O i x y) :
    ∃ a, Itv_value_d q f i x a ∧ M.mem a b := by
  have ib := (view.at_l yb).1
  haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,seg⟩ := view
  haveₛ⟨t,v,tag,tv,vb⟩ := yb
  haveₛ⟨s,key⟩ := I.total i x
  have sx := (sys.tags.nodes _).mpr ⟨i,x,ib,key,ax⟩
  have tx := (lim.projection.bound_l tv).1
  haveₛ⟨u,_,su⟩ := lim.projection.2.1 _ sx
  have rel := (sys.system.rel_at_l ((sys.tags.index _ _ _ key).mpr sx) ((sys.tags.index _ _ _ tag).mpr tx)
    (sys.system.identity _ sx) (sys.system.identity _ tx)).mpr ((sys.tags.relation_l key tag).mpr ⟨sx,tx,xy⟩)
  have uv := (lim.relation _ _ _ _ su tv).mpr rel
  obtain ⟨vv,by'⟩ := seg.iso.function.bound_l vb
  have inSeg := seg.down uv vv
  haveₛ⟨a,ay,ua⟩ := seg.iso.function.2.1 u inSeg
  exact ⟨a,⟨s,u,key,su,ua⟩,(seg.iso.member u inSeg v vv a ay b by' ua vb).mp uv⟩

end YesMetaZFC.SetTheory.LargeCardinal
