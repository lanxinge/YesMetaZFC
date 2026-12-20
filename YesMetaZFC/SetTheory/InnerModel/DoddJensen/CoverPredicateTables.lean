import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderChoice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapProjection

/-! # 实际层内函数的代表族和低表

代表是 Jensen 层 X 中的函数 v → X。函数图不必在 L 中，只有真值表和
比较表需要降到 L。每次只给有限个实际函数的值找共同的传递容器。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X Y v G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (pool : Dj_pool_d X v X G)
include Z pool

/-- 在较小的传递容器上复用原函数族的矩阵和重标定理。 -/
private theoremₛ Dj_pool_d.enclose_l {n} (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G) :
    ∃ T H, M.mem T X ∧ M.TransitiveSet T ∧ M.MemberSubset T X ∧ Dj_pool_d X v T H ∧
      (∀ i, M.mem (h i) H) ∧ M.MemberSubset H G := by
  obtain_dep ⟨_,_,oa,lev⟩ := pool.1.2
  obtain_dep ⟨T,tx,tr,_,_,val⟩ := dj_coord_enclosure_l Z oa lev pool.1.1 h
    (fun i => ((pool.2 _).mp (hg i)).2)
  obtain_dep ⟨H,small⟩ := dj_pool_exists_l Z pool.1 T
  have sub := pool.1.trans_l Z T tx
  refine ⟨T,H,tx,tr,sub,small,fun i => ?_,fun f fh => ?_⟩
  · obtain ⟨fn,fx⟩ := (pool.2 _).mp (hg i)
    exact (small.2 _).mpr ⟨fn.retarget_l (fun y z yz => val y z i yz),fx⟩
  · obtain ⟨fn,fx⟩ := (small.2 _).mp fh
    exact (pool.2 _).mpr ⟨fn.mono_target_l sub,fx⟩

/-- 先做函数重标，再把陪域从传递容器放回原层。 -/
theoremₛ Dj_pool_d.self_reindex_l (sub : M.MemberSubset L X) : Dj_projectable_d v L X G := by
  intro p f pl fp fg
  obtain_dep ⟨T,H,tx,_,low,small,hit,hg⟩ := pool.enclose_l Z (fun _ : Fin 1 => f) (fun _ => fg)
  obtain_dep ⟨g,gh,fn,read⟩ := (small.stock_l Z).reindex_l Z tx (fun _ h => h)
    (fun q ql _ => sub q ql) p f pl fp (hit 0)
  refine ⟨g,hg g gh,fn.mono_target_l low,fun i iv => ?_⟩
  obtain_dep ⟨j,jv,x,xt,row⟩ := read i iv
  exact ⟨j,jv,x,low x xt,row⟩

variable (e : Extensional M) in
private set_predicate Dj_diff_row_d / dj_diff_row_m (i z f g T) bound in M using e :=
  ⟪∀ x ∈ T, ∀ y ∈ T, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(i,y,g) →
    (z ∈ x ↔ z ∈ y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- 在每行的对称差中选一点。两值相同时任取该行的值即可。 -/
theoremₛ Dj_pool_d.self_distinguish_l : Dj_distinguish_d G := by
  intro f g fg gg
  have ⟨fn,fx⟩ := (pool.2 f).mp fg
  have ⟨gn,gx⟩ := (pool.2 g).mp gg
  obtain_dep ⟨_,_,oa,lev⟩ := pool.1.2
  obtain_dep ⟨T,tx,tr,_,_,val⟩ := dj_coord_enclosure_l Z oa lev pool.1.1
    (Fin.cases f (fun _ : Fin 1 => g)) (Fin.cases fx (fun _ => gx))
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_diff_row_m
    delta0 := deltaₛ .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp
      (rd_entry0_delta_l ..) (.imp (.iff (.mem ..) (.mem ..)) (.atom ..))))) }
  let σ : Env M 3 := ⟨Fin.cases f (Fin.cases g (fun _ => T)),fun _ => T⟩
  have read z i : φ.denote σ z i ↔ Dj_diff_row_d i z f g T := readₛ dj_diff_row_sat_l Z.1 _
  obtain_dep ⟨r,rx,rn,sel⟩ := ja_uniform_l Z oa lev pool.1.1 tx φ σ
    (Fin.cases fx (Fin.cases gx (fun _ => tx))) (by
      intro i iv
      obtain_dep ⟨x,_,ix⟩ := fn.2.1 i iv
      obtain_dep ⟨y,_,iy⟩ := gn.2.1 i iv
      have xt := val i x 0 ix
      have yt := val i y 1 iy
      have choose : ∃ z, M.mem z T ∧ ((M.mem z x ↔ M.mem z y) → x = y) := by
        by_cases eq : x = y
        · exact ⟨x,xt,fun _ => eq⟩
        apply Classical.byContradiction
        intro no
        apply eq
        refine Z.1.eq_of_same_members x y (fun z => ⟨fun zx => ?_,fun zy => ?_⟩)
        · exact Classical.byContradiction fun h => no ⟨z,tr x xt z zx,fun e => (h (e.mp zx)).elim⟩
        · exact Classical.byContradiction fun h => no ⟨z,tr y yt z zy,fun e => (h (e.mpr zy)).elim⟩
      obtain_dep ⟨z,zt,test⟩ := choose
      refine ⟨z,zt,(read z i).mpr fun a _ b _ ia ib => ?_⟩
      exact (fn0_function_l k fn).1.2 i x a ix ia ▸ (fn0_function_l k gn).1.2 i y b iy ib ▸ test)
  have rg := (pool.2 r).mpr ⟨rn.mono_target_l (pool.1.trans_l Z T tx),rx⟩
  exact ⟨r,rg,fun i x y z ix iy iz => (read z i).mp (sel i z iz)
    x (val i x 0 ix) y (val i y 1 iy) ix iy⟩

variable (known : ∀ ⦃x⦄, M.mem x X → Ra_bounded_d v x → M.mem x L)
include known

/-- 有界式的真值表在 L 中，逐行选出的全域见证函数仍在前驱层。 -/
theoremₛ Dj_pool_d.self_choice_l : Dj_choice_d v L G := by
  obtain_dep ⟨_,_,oa,lev⟩ := pool.1.2
  have vx := pool.1.1
  have fx {n} (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G) i := ((pool.2 _).mp (hg i)).2
  constructor
  · intro n h hg φ d c
    obtain_dep ⟨S,sx,read⟩ := dj_trace_l Z oa lev vx h (fx h hg) φ d c
    exact ⟨S,known sx (.inl fun i hi => ((read i).mp hi).1),read⟩
  · intro n h hg t ht φ d c
    obtain_dep ⟨S,sx,read⟩ := dj_trace_l Z oa lev vx h (fx h hg)
      (Formula.existsMem t φ) (.existsMem t d) ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,c⟩)
    obtain_dep ⟨g,gx,fn,pick⟩ := dj_choose_witness_l Z oa lev vx sx
      (fun i hi => ((read i).mp hi).1) h (fx h hg) t ht φ d c (fun i hi => ((read i).mp hi).2)
    exact ⟨g,(pool.2 g).mpr ⟨fn,gx⟩,fun i iv val => pick i ((read i).mpr ⟨iv,val⟩)⟩

omit pool in
/-- 共同坐标只需能沿 X 中的两张低投影重标。 -/
theoremₛ Dj_host_d.joint_l {ω δ N j} (host : Dj_host_d v X) (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal v) (base : Dj_frame_d k v L δ N j)
    (pre : Dj_projectable_d v X X G) : Dj_joint_d v δ j X G := by
  obtain_dep ⟨_,_,oa,lev⟩ := host.2
  obtain_dep ⟨p,q,px,qx,fp,fq,joint⟩ := ja_coordinates_l Z hw oa lev lim host.1
  have pl := known px (.inr fp.1)
  have ql := known qx (.inr fq.1)
  intro i l id ld
  obtain_dep ⟨t,td,tp,tq⟩ := base.combine_l Z pl ql fp fq joint id ld
  exact ⟨t,p,q,td,tp,tq,fun f => pre p f px fp,fun f => pre q f qx fq⟩

/-- 在 X 中编码两个低坐标。投影图是有界二元关系，故 L 能读出它们，
而预合成仍在 X 中进行。 -/
theoremₛ Dj_pool_d.self_extender_l {ω δ N j} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal v)
    (base : Dj_frame_d k v L δ N j) : Dj_ext_d k v L δ δ N j X G ∧ Dj_joint_d v δ j X G := by
  obtain_dep ⟨_,_,oa,lev⟩ := pool.1.2
  obtainₛ Q,sq := ⟪v ×ₖ v⟫
  have qx := pool.1.product_l Z pool.1.1 pool.1.1 sq
  have full T (low : M.MemberSubset T Q) (tx : M.mem T X) :=
    known tx ((ra_bounded_iff_l sq).mpr (.inr low))
  have share := pool.1.joint_l Z known hw lim base (pool.self_reindex_l Z (L := X) (fun _ h => h))
  have dir : Dj_directed_d v δ j := by
    intro i l id ld
    obtain_dep ⟨t,a,b,td,ta,tb,_⟩ := share id ld
    exact ⟨t,a,b,td,ta,tb⟩
  obtain_dep ⟨x,xv⟩ := lim.2.1
  have xl := known (pool.1.trans_l Z v pool.1.1 x xv) (.inl (lim.1.transitive x xv))
  obtain_dep ⟨y,_,xy⟩ := base.inject.1.2.2 x xl
  have ne : ∃ y, M.mem y δ := by
    refine ⟨y,?_⟩
    transferₛ from xv via base.delta using [xy,base.move] reading Formula.satisfies_mem_iff
  have both f g (fg : M.mem f G) (gg : M.mem g G) :
      Dj_matrix_in_d v L (Dj_apply_d f g Eq) ∧ Dj_matrix_in_d v L (Dj_apply_d f g M.mem) := by
    obtain_dep ⟨T,H,tx,_,_,part,hit,_⟩ := pool.enclose_l Z
      (Fin.cases f (fun _ : Fin 1 => g)) (Fin.cases fg (fun _ => gg))
    have cut := (part.stock_l Z).extender_l Z base (fun _ h => h) ne dir sq qx full tx (fun _ h => h)
    exact ⟨cut.equal f g (hit 0) (hit 1),cut.member f g (hit 0) (hit 1)⟩
  exact ⟨⟨base,fun _ h => h,ne,dir,fun f fg => ((pool.2 f).mp fg).1,
    fun f g fg gg => (both f g fg gg).1,fun f g fg gg => (both f g fg gg).2⟩,share⟩

end YesMetaZFC.SetTheory.InnerModel
