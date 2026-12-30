import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedClosure
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation

/-! # 给定序数界以下的有限支撑壳

空支撑给出嵌入的像，单点支撑给出每个低坐标。壳对有限基运算封闭，
所以也对内部有限列及函数求值封闭。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

structure Eg_hull_d (ω X j d χ B : M.Domain) : Prop where
  read : ∀ y, M.mem y B ↔ Eg_span_d ω X j d χ y
  closed : Rd_closed_d B
  image : ∀ x y, Rd_entry_d x y j → M.mem y B
  low : M.MemberSubset χ B

private set_predicate Eg_coord_d / eg_coord_m (z d D F) in M :=
  ⟪∀ s ∈ D, ∀ v ∈ d, rd_entry0_sat_l(z,v,s) → rd_entry0_sat_l(s,v,F)⟫

private theoremₛ eg_coord_delta_l {l} (z d D F : Term l) : (eg_coord_m z d D F).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

theoremₛ eg_constant_l (χ : M.Domain) (xy : Rd_entry_d x y j) : Eg_span_d ω X j d χ y := by
  haveₛ⟨o,zero,ow⟩ := hw.1.1
  have od := hw.subset_limitOrdinal k (crit.limit_l Z emb) _ ow
  have ox := src.transitive _ crit.source _ od
  have oo := crit.fixed _ od
  have xx := emb.inject.1.input_mem_of_pairMember xy
  have cl := src.closed
  haveₛ⟨p,px,tag⟩ := cl.pair_l k ox xx
  haveₛ⟨f,fx,one⟩ := cl.exists_l k .pair px px px
  have val : Rd_entry_d o x f := ⟨p,tag,(one p).mpr (.inl rfl)⟩
  haveₛ⟨f',_,ff⟩ := emb.inject.1.2.2 f fx
  have lifted : Rd_entry_d o y f' := by
    transferₛ from val via emb.delta using [oo,xy,ff,rd_entry0_delta_l] reading rd_entry0_sat_l
  obtainₛ D,single := ⟪{o}⟫
  have empty (a) : Fn0_d o a o :=
    ⟨fun p h => (zero p h).elim,fun i h => (zero i h).elim,fun i h => (zero i h).elim⟩
  have space : Ep_space_d d o D := by
    intro s
    refine (single s).trans ⟨fun eq => eq.symm ▸ empty d,fun h => ?_⟩
    exact h.ext_l Z.1 (empty d) (fun i hi => (zero i hi).elim)
  refine ⟨o,ow,o,⟨empty χ,fun i h => (zero i h).elim⟩,f,fx,⟨D,space,?_,?_,?_⟩,f',ff,lifted⟩
  · intro r rf
    have eq : r = p := ((one r).mp rf).elim id id
    balance [eq.symm]
  · balance via []
  · rintro i _ u _ v _ ⟨r,a,rf⟩ ⟨s,b,sf⟩
    have rp : r = p := ((one r).mp rf).elim id id
    have sp : s = p := ((one s).mp sf).elim id id
    chaseₛ

/-- 同一份低层投影函数适用于 j(d) 以下的每个单点支撑。 -/
theoremₛ Wd_crit_d.projection_l (low : Eg_source_d ω d V) (dv : M.mem d V) (sub : M.MemberSubset V X) :
    ∃ n F, Num_d 1 n ∧ M.mem n ω ∧ M.mem F V ∧ Ep_fun_d d d n F ∧
      ∀ q y, Fn0_d n d' q → (∀ i, M.mem i n → Rd_entry_d i y q) → Ee_value_d j q F y := by
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,step,nw⟩ := hw.1.2 z zw
  haveₛ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw emb crit.image nw
  have zd := hw.subset_limitOrdinal k (crit.limit_l Z emb) _ zw
  have zz := crit.fixed _ zd
  have zv := low.transitive d dv z zd
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (R y x) ⟪⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let e : Env M 1 := ⟨fun _ => z,fun _ => V⟩
  have sat v s : φ.toBinarySchema.denote e v s ↔ Rd_entry_d z v s := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨F,fx,fn,read⟩ := low.uniform_l Z nw sp dv φ e (fun _ => zv)
    (fun s sd => (((sp s).mp sd).2.1 z step.predecessor_mem).imp fun v h => ⟨h.1,(sat v s).mpr h.2⟩)
  have proj : Eg_coord_d z d D F := by
    intro s sd v _ zv
    haveₛ⟨u,_,su⟩ := fn.2.1 s sd
    have zu := (sat u s).mp (read s u su)
    exact (fn0_function_l k ((sp s).mp sd)).1.2 z u v zu zv ▸ su
  haveₛ⟨F',_,ff⟩ := emb.inject.1.2.2 F (sub F fx)
  have target : Eg_coord_d z d' D' F' := by
    transferₛ from proj via emb.delta using [zz,crit.image,dd,ff,eg_coord_delta_l] reading eg_coord_sat_l
  refine ⟨n,F,⟨z,zero,step⟩,nw,fx,⟨D,sp,fn⟩,?_⟩
  intro q y hq const
  have zy := const z step.predecessor_mem
  exact ⟨F',ff,target q ((sp' q).mpr hq) y (hq.bound_l zy).2 zy⟩

theoremₛ eg_coordinate_l (cd : M.MemberSubset χ d') (yc : M.mem y χ) :
    Eg_span_d ω X j d χ y := by
  haveₛ⟨n,F,⟨z,zero,step⟩,nw,fx,⟨D,sp,fn⟩,proj⟩ := crit.projection_l Z hw src emb src crit.source (fun _ h => h)
  obtainₛ q,hq,at' := ⟪n ↦ y ∈ χ⟫ using I
  have single i (hi : M.mem i n) : i = z :=
    ((step i).mp hi).elim (fun h => (zero _ h).elim) (Z.1.eq_of_same_members i z)
  have ft := fn0_of_function_l k hq
  exact ⟨n,nw,q,⟨ft,fun i hi u hu _ _ _ _ => (single i hi).trans (single u hu).symm⟩,
    F,fx,⟨D,sp,fn.mono_target_l (src.transitive _ crit.source)⟩,
    proj q y (ft.mono_target_l cd) (fun i h => (at' i y).mpr ⟨h,rfl⟩)⟩

theoremₛ eg_hull_l (ty : M.TransitiveSet Y) (cd) :
    ∃ B, Eg_hull_d ω X j d χ B := by
  obtainₛ B,b := ⟪y ∈ Y | Eg_span_d(ω,X,j,d,χ,y)⟫
  have read y : M.mem y B ↔ Eg_span_d ω X j d χ y :=
    (b y).trans ⟨And.right,fun h => ⟨h.mem_l Z hw src emb crit.image ty,h⟩⟩
  refine ⟨B,read,?_,fun _ y xy => (read y).mpr (eg_constant_l Z hw src emb crit χ xy),
    fun y yc => (read y).mpr (eg_coordinate_l Z hw src emb crit cd yc)⟩
  exact fun _ x y z xb yb zb w op => (read w).mpr
    (((read x).mp xb).rud_l Z hw src emb crit cd ((read y).mp yb) ((read z).mp zb) op)

omit crit in
/-- 对基本运算封闭且含常值像的集合，只要含求值所用的各个坐标，
也含该值。不要求这个集合本身是一个支撑壳。 -/
theoremₛ Eg_at_d.rud_mem_l (image : Rd_entry_d d d' j)
    (cl : Rd_closed_d H) (im : ∀ x y, Rd_entry_d x y j → M.mem y H)
    (nw : M.mem n ω) (seed : Fn0_d n H q) (rep : Eg_at_d X j d n q y) : M.mem y H := by
  haveₛ⟨D,D',_,sp,dd,_⟩ := src.spaces_l Z hw emb image nw
  haveₛ⟨f,fx,fun',f',ff,qy⟩ := rep
  haveₛ⟨P,px,ran⟩ := src.closed.exists_l k .range fx fx fx
  haveₛ⟨P',_,pp⟩ := emb.inject.1.2.2 P px
  have orig := (fun'.at_l Z.1 sp).retarget_l (C := P) fun x z xz => (ran z).mpr ⟨x,xz⟩
  have dst : Fn0_d D' P' f' := by
    transferₛ from orig via emb.delta using [dd,pp,ff,fn0_delta_l] reading fn0_sat_l
  have qb := rd_finite_seq_mem_l Z hw cl (im _ _ image) nw (fn0_function_l k seed)
  exact cl.value_l k (im _ _ ff) qb (fn0_function_l k dst).1 qy

/-- 壳中已有每个坐标时，有限列的组合和代表函数的求值也在壳中。 -/
theoremₛ Eg_hull_d.apply_l (h : Eg_hull_d ω X j d χ B)
    (nw : M.mem n ω) (seed : Fn0_d n B q) (rep : Eg_at_d X j d n q y) : M.mem y B :=
  rep.rud_mem_l Z hw src emb crit.image h.closed h.image nw seed

end YesMetaZFC.SetTheory.LargeCardinal
