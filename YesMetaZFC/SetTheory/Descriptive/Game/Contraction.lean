import YesMetaZFC.SetTheory.Descriptive.Game.AnswerContinuity
open scoped YesMetaZFC.Tactic.Slim

/-! # 在任意集合的实数值函数空间上解递缩方程

每个状态 p 有唯一后继 q 及一张应答图 f，方程为 x(p) = f(x(q))。
若每个应答都比输入多确定一位，则任意初始表的迭代从第 i + 1 次起
在所有状态的第 i 位稳定。全部迭代和归纳都沿模型内的 ω。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Mm_route_d / mm_route_m (J p q f) in M :=
  ⟪∃ c, Rd_entry_d(p,c,J) ∧ KPair_d(c,q,f)⟫

structure Mm_system_d (ω B S J : M.Domain) : Prop where
  function : M.IsSetFunction I J
  route : ∀ p, M.mem p S → ∃ q f, M.mem q S ∧ Fn0_d B B f ∧ Alt_gain_d ω f ∧ Mm_route_d J p q f

set_predicate Mm_update_d / mm_update_m (J U V) in M :=
  ⟪∀ p q f x y, Mm_route_d(J,p,q,f) → Rd_entry_d(q,x,U) → Rd_entry_d(p,y,V) → Rd_entry_d(x,y,f)⟫

set_predicate Mm_later_d / mm_later_m (G p i b) in M :=
  ⟪∃ n U x, i ∈ n ∧ Rd_entry_d(n,U,G) ∧ Rd_entry_d(p,x,U) ∧ Rd_entry_d(i,b,x)⟫

variable {ω B S J A G : M.Domain} (base : Baire_d I ω B) (sys : Mm_system_d Z ω B S J)

include sys in
theoremₛ Mm_system_d.unique_l {p q f r g} (a : Mm_route_d J p q f) (b : Mm_route_d J p r g) :
    q = r ∧ f = g := by
  obtain ⟨c,pc,cf⟩ := a
  obtain ⟨d,pd,dg⟩ := b
  exact kpair_injective_l M cf (sys.function.2 _ _ _ pd pc ▸ dg)

include sys in
theoremₛ Mm_system_d.update_l {U} (fu : Fn0_d S B U) : ∃ V, Fn0_d S B V ∧ Mm_update_d J U V := by
  obtainₛ (point) V,fv,read := ⟪p ∈ S ↦ y ∈ B |
    ∃ q f x, Mm_route_d(J,p,q,f) ∧ Rd_entry_d(q,x,U) ∧ Rd_entry_d(x,y,f)⟫ using I
  case value =>
    intro p hp
    obtain ⟨q,f,hq,ff,_,pf⟩ := sys.route p hp
    obtain ⟨x,hx,qx⟩ := fu.2.1 _ hq
    obtain ⟨y,hy,xy⟩ := ff.2.1 _ hx
    refine ⟨y,hy,⟨q,f,x,pf,qx,xy⟩,?_⟩
    rintro z ⟨r,g,t,rg,rt,tz⟩
    obtain ⟨rfl,rfl⟩ := sys.unique_l Z rg pf
    obtain rfl := (fn0_function_l k fu).1.2 _ _ _ rt qx
    exact (fn0_function_l k ff).1.2 _ _ _ xy tz
  refine ⟨V,fn0_of_function_l k fv,fun p q f x y pf qx py => ?_⟩
  obtain ⟨_,r,g,t,rg,rt,ty⟩ := (read _ _).mp py
  obtain ⟨rfl,rfl⟩ := sys.unique_l Z rg pf
  obtain rfl := (fn0_function_l k fu).1.2 _ _ _ rt qx
  exact ty

include base sys in
private theoremₛ mm_path_l (dc : Dc_d I ω) (space : M.IsFunctionSpace I A S B) :
    ∃ G, Fn0_d ω A G ∧ ∀ i j U V, M.SuccessorOf j i →
      Rd_entry_d i U G → Rd_entry_d j V G → Mm_update_d J U V := by
  obtain ⟨o,_,ow⟩ := base.1.1.1
  obtain ⟨x,fx,_⟩ := ZF.exists_constantFunction Z I (source := ω) ow
  obtain ⟨c,fc,_⟩ := ZF.exists_constantFunction Z I (source := S) ((base.2 x).mpr fx)
  obtainₛ R,rel,read := ⟪U, V ∈ A | Mm_update_d(J,U,V)⟫ using I
  obtain ⟨G,fg,_,step⟩ := dc A R c ((space c).mpr fc) (by
    intro U hu
    obtain ⟨V,fv,up⟩ := sys.update_l Z (fn0_of_function_l k ((space U).mp hu))
    have hv := (space _).mpr (fn0_function_l k fv)
    exact ⟨V,hv,(read _ _).mpr ⟨hu,hv,up⟩⟩)
  exact ⟨G,fn0_of_function_l k fg,fun i j U V s a b => ((read _ _).mp (step i j U V s a b)).2.2⟩

variable (space : M.IsFunctionSpace I A S B) (fg : Fn0_d ω A G)
  (step : ∀ i j U V, M.SuccessorOf j i → Rd_entry_d i U G → Rd_entry_d j V G → Mm_update_d J U V)
include base sys space fg step in
private theoremₛ mm_stable_l :
    ∀ p, M.mem p S → ∀ i, M.mem i ω → ∀ a b, Mm_later_d G p i a → Mm_later_d G p i b → a = b := by
  have hw := base.1
  have ow := hw.isOrdinal k
  have earlier {i n U} (inn : M.mem i n) (nU : Rd_entry_d n U G) :
      ∃ m V, Rd_entry_d m V G ∧ M.MemberSubset i m ∧ Mm_update_d J V U := by
    obtain ⟨m,mw,sn⟩ := hw.exists_predecessor_of_mem_of_nonempty Z (fg.bound_l nU).1 ⟨i,inn⟩
    obtain ⟨V,_,mV⟩ := fg.2.1 _ mw
    have im : M.MemberSubset i m := ((sn i).mp inn).elim
      (fun h => (ow.mem mw).transitive _ h) (fun h j hj => (h j).mp hj)
    exact ⟨m,V,mV,im,step _ _ _ _ sn mV nU⟩
  have all : ∀ n, M.mem n ω → ∀ i, M.mem i n → ∀ p, M.mem p S →
      ∀ a b, Mm_later_d G p i a → Mm_later_d G p i b → a = b := by
    apply hw.induction
    · letₛ D := ⟪n ∈ ω | ∀ i ∈ n, ∀ p ∈ S, ∀ a b,
        Mm_later_d(G,p,i,a) → Mm_later_d(G,p,i,b) → a = b⟫
      exact ⟨D,hD⟩
    · exact fun n he i hi => (he i hi).elim
    intro n nw ih m sm i im
    rcases (sm i).mp im with h | eq
    · exact ih i h
    have same := Z.1.eq_of_same_members i n eq
    subst i
    rintro p hp a b ⟨r,U,x,nr,rU,px,na⟩ ⟨t,V,y,nt,tV,py,nb⟩
    obtain ⟨q,f,hq,_,gain,pq⟩ := sys.route _ hp
    obtain ⟨r',U',ru,nn,up⟩ := earlier nr rU
    obtain ⟨t',V',tv,mm,vp⟩ := earlier nt tV
    obtain ⟨x',_,qx⟩ := ((space _).mp (fg.bound_l ru).2).2.2 q hq
    obtain ⟨y',hy,qy⟩ := ((space _).mp (fg.bound_l tv).2).2.2 q hq
    have same : Alt_same_d n x' y' := by
      intro j jn d jd
      obtain ⟨c,_,jc⟩ := ((base.2 _).mp hy).2.2 j (ow.transitive _ nw _ jn)
      exact (ih j jn q hq c d ⟨t',V',y',mm _ jn,tv,qy,jc⟩ ⟨r',U',x',nn _ jn,ru,qx,jd⟩) ▸ jc
    have nay := gain x' x y' y (up _ _ _ _ _ pq qx px) (vp _ _ _ _ _ pq qy py) n nw same a na
    have vy := (space _).mp (fg.bound_l tV).2
    exact ((base.2 y).mp (vy.output_mem_of_pairMember py)).1.2 _ _ _ nay nb
  intro p hp i hi
  obtain ⟨m,sm,hm⟩ := hw.1.2 i hi
  exact all m hm i sm.predecessor_mem p hp

include base space fg in
private theoremₛ mm_later_total_l {p i} (hp : M.mem p S) (hi : M.mem i ω) :
    ∃ a, M.mem a ω ∧ Mm_later_d G p i a := by
  obtain ⟨n,sn,nw⟩ := base.1.1.2 _ hi
  obtain ⟨U,ua,nu⟩ := fg.2.1 n nw
  obtain ⟨x,hx,px⟩ := ((space _).mp ua).2.2 p hp
  obtain ⟨a,ha,ia⟩ := ((base.2 _).mp hx).2.2 i hi
  exact ⟨a,ha,n,U,x,sn.predecessor_mem,nu,px,ia⟩

set_predicate Mm_answer_d / mm_answer_m (G p y) in M :=
  ⟪∀ i a, Rd_entry_d(i,a,y) ↔ Mm_later_d(G,p,i,a)⟫

include base sys in
/-- 各位的稳定值组成内部函数，且重新应用方程不改变任何一位。 -/
theoremₛ Mm_system_d.solve_l (dc : Dc_d I ω) : ∃ V, Fn0_d S B V ∧ Mm_update_d J V V := by
  obtainₛ A, functions := ⟪S ⟶ B⟫ using I
  obtain ⟨G,fg,step⟩ := mm_path_l Z base sys dc functions
  have same := mm_stable_l Z base sys functions fg step
  have rule {p i a} (h : Mm_later_d G p i a) : M.mem i ω ∧ M.mem a ω := by
    obtain ⟨n,U,x,_,nU,px,ia⟩ := h
    have hx := ((functions _).mp (fg.bound_l nU).2).output_mem_of_pairMember px
    exact (fn0_of_function_l k ((base.2 _).mp hx)).bound_l ia
  obtainₛ (point) V,fn,read := ⟪p ∈ S ↦ y ∈ B | y ∈ B ∧ Mm_answer_d(G,p,y)⟫ using I
  case total =>
    intro p hp
    obtainₛ (point) y,fy,graph := ⟪i ∈ ω ↦ a ∈ ω | Mm_later_d(G,p,i,a)⟫ using I
    case value =>
      intro i hi
      obtain ⟨a,ha,h⟩ := mm_later_total_l Z base functions fg hp hi
      exact ⟨a,ha,h,fun b hb => same p hp i hi a b h hb⟩
    have yb := (base.2 y).mpr fy
    have law : Mm_answer_d G p y := fun i a => (graph _ _).trans
      ⟨And.right,fun h => ⟨(rule h).1,h⟩⟩
    exact ⟨y,⟨yb,law⟩⟩
  case unique =>
    intro p _ y z hy hz
    exact ((base.2 y).mp hy.1).1.1.eq_of_pairMember_iff Z.1
      ((base.2 z).mp hz.1).1.1 (fun i a => (hy.2 i a).trans (hz.2 i a).symm)
  refine ⟨V,fn0_of_function_l k fn,fun p q f x y route qx py => ?_⟩
  obtain ⟨ps,yb,hy⟩ := (read p y).mp py
  obtain ⟨qs,xb,hx⟩ := (read q x).mp qx
  obtain ⟨q',f',_,ff,gain,route'⟩ := sys.route _ ps
  have ⟨eq,ef⟩ := sys.unique_l Z route' route
  subst q' f'
  obtain ⟨z,zb,xz⟩ := ff.2.1 x xb
  have fy := (base.2 y).mp yb
  have fz := (base.2 z).mp zb
  have ey : z = y := by
    apply (fn0_of_function_l k fz).ext_l Z.1 (fn0_of_function_l k fy)
    intro i hi
    obtain ⟨n,sn,nw⟩ := base.1.1.2 i hi
    obtain ⟨m,sm,mw⟩ := base.1.1.2 n nw
    obtain ⟨U,ua,nu⟩ := fg.2.1 n nw
    obtain ⟨W,wa,mw'⟩ := fg.2.1 m mw
    obtain ⟨u,_,qu⟩ := ((functions _).mp ua).2.2 _ qs
    obtain ⟨w,_,pw⟩ := ((functions _).mp wa).2.2 _ ps
    have uw := step _ _ _ _ sm nu mw' _ _ _ _ _ route qu pw
    have agree : Alt_same_d i u x := fun j ji b jb =>
      (hx j b).mpr ⟨n,U,u,(sn _).mpr (.inl ji),nu,qu,jb⟩
    obtain ⟨a,_,ia⟩ := ((base.2 w).mp ((functions W).mp wa |>.output_mem_of_pairMember pw)).2.2 _ hi
    exact ⟨a,gain _ _ _ _ uw xz _ hi agree _ ia,(hy _ _).mpr
      ⟨m,W,w,(sm _).mpr (.inl sn.predecessor_mem),mw',pw,ia⟩⟩
  exact ey ▸ xz

end YesMetaZFC.SetTheory.Descriptive
