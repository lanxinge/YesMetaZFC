import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateImage
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 代表下降链在交换图上的反射

早期壳仅须把目标坐标逐点交给后续壳。若 j ∘ σ 在所用的低表上等于 r，
且全部目标坐标都在 j 的值域中，便可沿函数真实取值，违反正则公理。
每次只需给相邻两张函数图找一个值域界，因此 σ 也可取同长迭代的复制图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η X r D E w C A B U V σ j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X X r

set_predicate Dj_gap_points_d / dj_gap_points_m (ω w C) in M :=
  ⟪∀ s, s ∈ C ↔ ∃ n ∈ ω, ∃ p f, rd_entry0_sat_l(n,p,w) ∧ kpair0_sat_l(p,f,s)⟫

variable (e : Extensional M) in
/-- 早期壳要搜索的反证。只核对源代表与相邻比较表，保留目标坐标。 -/
set_predicate Dj_gap_bad_d / dj_gap_bad_m (ω η X r w C) in M using e :=
  ⟪∃ D E, (∀ p, p ∈ D ↔ Dj_gap_code_d(η,X,X,r,p)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,E) ↔ p ∈ D ∧ q ∈ D ∧ Dj_gap_edge_d(r,p,q)) ∧
    Fn0_d(ω,D,w) ∧ (∀ i l p q, KP.succ0_sat_l(l,i) → rd_entry0_sat_l(i,p,w) →
      rd_entry0_sat_l(l,q,w) → rd_entry0_sat_l(q,p,E)) ∧ Dj_gap_points_d(ω,w,C)⟫

/-- 纯集合语言的反证与逐项使用的代表读法一致。 -/
theoremₛ dj_gap_bad_iff_l :
    Dj_gap_bad_d ω η X r w C ↔
      ∃ D E, Dj_gap_raw_d η X X r D E ∧ Fn0_d ω D w ∧ Wf_desc_d E w ∧ Dj_gap_points_d ω w C := by
  have code p : Dj_gap_code_d η X X r p ↔ ∃ x : Rep, KPair_d M p x.fn x.pt := by
    constructor
    · rintro ⟨f,fx,s,tag,v,ve,δ,vd,sd,fn⟩
      exact ⟨⟨v,δ,f,s,ve,vd,sd,fx,fn⟩,tag⟩
    · rintro ⟨x,tag⟩
      exact ⟨x.fn,x.member,x.pt,tag,x.dom,x.low,x.image,x.move,x.index,x.graph⟩
  constructor
  · rintro ⟨D,E,dom,edge,rest⟩
    exact ⟨D,E,⟨fun p => (dom p).trans (code p),fun p q => edge p q⟩,rest⟩
  · rintro ⟨D,E,h,rest⟩
    exact ⟨D,E,fun p => (h.domain p).trans (code p).symm,fun p q => h.edge (p := p) (q := q),rest⟩

private set_predicate Dj_gap_read_d / dj_gap_read_m (w σ j y) in M :=
  ⟪∃ n p f s g u, rd_entry0_sat_l(n,p,w) ∧ kpair0_sat_l(p,f,s) ∧
    rd_entry0_sat_l(f,g,σ) ∧ rd_entry0_sat_l(u,s,j) ∧ rd_entry0_sat_l(u,y,g)⟫

private set_predicate Dj_gap_row_d / dj_gap_row_m (X d e f g H) in M :=
  ⟪∀ i ∈ d, ∀ l ∈ e, ∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(i,l,H) →
    rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(l,y,g) → x ∈ y⟫

private theoremₛ dj_gap_row_delta_l {n} (X d e f g H : Term n) : (dj_gap_row_m X d e f g H).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))

variable (hw : M.IsOmega ω) (raw : Dj_gap_raw_d η X X r D E)
  (fn : Fn0_d ω D w) (desc : Wf_desc_d E w)

include Z raw fn hw in
/-- 预留目标坐标的代价至多为 ω。无需把代表函数或整个反证列放进壳。 -/
theoremₛ Dj_gap_raw_d.points_l :
    ∃ C, Dj_gap_points_d ω w C ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) C ω := by
  obtainₛ A,ua := ⟪⋃ D⟫
  obtainₛ B,ub := ⟪⋃ A⟫
  obtainₛ (point) f,hf,row := ⟪i ∈ ω ↦ s ∈ B | ∃ p g, rd_entry0_sat_l(i,p,w) ∧ kpair0_sat_l(p,g,s)⟫ using I
  case value =>
    intro i iw
    obtain_dep ⟨p,pd,ip⟩ := fn.2.1 i iw
    obtain_dep ⟨x,tag⟩ := (raw.domain p).mp pd
    obtain_dep ⟨z,zp,tz⟩ := (kpair_union_l M tag x.pt).mpr (.inr rfl)
    refine ⟨x.pt,(ub _).mpr ⟨z,(ua _).mpr ⟨p,pd,zp⟩,tz⟩,⟨p,x.fn,ip,tag⟩,?_⟩
    rintro s ⟨q,g,iq,tag'⟩
    exact (kpair_injective_l M ((fn0_function_l k fn).1.2 i p q ip iq ▸ tag) tag').2
  obtainₛ C,ran := ⟪ranₛ(f)⟫ via Z, hf
  have self := ZF.exists_inclusionInjection Z I (source := ω) (target := ω) (fun _ h => h)
  refine ⟨C,fun s => (ran s).trans ?_,ZF.range_size_l I Z (hw.isOrdinal k) self hf ran⟩
  exact exists_congr fun i => row i s

variable (src : Ra_delta_map_d k A U σ) (dst : Ra_delta_map_d k B V j)
  (room : ∀ x z : Rep, ∃ T, M.mem T A ∧ Fn0_d x.dom T x.fn ∧ Fn0_d z.dom T z.fn)
  (commute : ∀ ⦃x z⦄, Rd_entry_d x z r → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z j)
include src dst room commute

/-- 交换只用两份域和相邻的一张表。两个坐标的原像没有必要属于 σ 的值域。 -/
private theoremₛ dj_gap_back_l {x z : Rep} {f g i l b d}
    (test : x.test z M.mem) (xf : Rd_entry_d x.fn f σ) (zg : Rd_entry_d z.fn g σ)
    (ix : Rd_entry_d i x.pt j) (lz : Rd_entry_d l z.pt j)
    (ib : Rd_entry_d i b f) (ld : Rd_entry_d l d g) :
    M.mem b d := by
  obtain_dep ⟨H,K,hk,hit,yes⟩ := test
  obtain_dep ⟨u,du,ud⟩ := commute x.move
  obtain_dep ⟨v,ev,ve⟩ := commute z.move
  obtain_dep ⟨P,hp,pk⟩ := commute hk
  have iu : M.mem i u := by transferₛ from x.index via dst.delta using [ix,ud] reading Formula.satisfies_mem_iff
  have lv : M.mem l v := by transferₛ from z.index via dst.delta using [lz,ve] reading Formula.satisfies_mem_iff
  have il : Rd_entry_d i l P := by transferₛ from hit via dst.delta using [ix,lz,pk] reading rd_entry0_sat_l
  obtain_dep ⟨T,ta,ft,gt⟩ := room x z
  obtain_dep ⟨Y,_,ty⟩ := src.inject.1.2.2 T ta
  have ff : Fn0_d u Y f := by transferₛ from ft via src.delta using [du,ty,xf] reading fn0_sat_l
  have gg : Fn0_d v Y g := by transferₛ from gt via src.delta using [ev,ty,zg] reading fn0_sat_l
  have row : Dj_gap_row_d T x.dom z.dom x.fn z.fn H := by
    intro a _ c _ b _ d _ ac ab cd
    obtain_dep ⟨b',d',ab',cd',bd⟩ := yes ac
    exact (fn0_function_l k x.graph).1.2 a b' b ab' ab ▸ (fn0_function_l k z.graph).1.2 c d' d cd' cd ▸ bd
  have row' : Dj_gap_row_d Y u v f g P := by
    transferₛ from row via src.delta using [ty,du,ev,xf,zg,hp,dj_gap_row_delta_l]
  exact row' i iu l lv b (ff.bound_l ib).2 d (gg.bound_l ld).2 il ib ld

include raw fn desc hw
/-- 若两图在低表上交换，目标坐标中至少一个逃出后图的值域。 -/
theoremₛ Dj_gap_raw_d.escape_l (inside : M.MemberSubset X A) (pts : Dj_gap_points_d ω w C) :
    ¬ ∀ s, M.mem s C → ∃ x, Rd_entry_d x s j := by
  intro hit
  obtainₛ V',un := ⟪⋃ U⟫
  obtainₛ W,read := ⟪y ∈ V' | Dj_gap_read_d(w,σ,j,y)⟫
  have value i (iw : M.mem i ω) : ∃ p f s g u y, Rd_entry_d i p w ∧ KPair_d M p f s ∧
      Rd_entry_d f g σ ∧ Rd_entry_d u s j ∧ Rd_entry_d u y g ∧ M.mem y W := by
    obtain_dep ⟨p,pd,ip⟩ := fn.2.1 i iw
    obtain_dep ⟨x,tag⟩ := (raw.domain p).mp pd
    obtain_dep ⟨g,_,fg⟩ := src.inject.1.2.2 x.fn (inside _ x.member)
    obtain_dep ⟨u,us⟩ := hit x.pt ((pts _).mpr ⟨i,iw,p,x.fn,ip,tag⟩)
    obtain_dep ⟨v,dv,vd⟩ := commute x.move
    have uv : M.mem u v := by transferₛ from x.index via dst.delta using [us,vd] reading Formula.satisfies_mem_iff
    obtain_dep ⟨T,ta,ft,_⟩ := room x x
    obtain_dep ⟨Y,yu,ty⟩ := src.inject.1.2.2 T ta
    have gg : Fn0_d v Y g := by transferₛ from ft via src.delta using [dv,ty,fg] reading fn0_sat_l
    obtain_dep ⟨y,hy,uy⟩ := gg.2.1 u uv
    exact ⟨p,x.fn,x.pt,g,u,y,ip,tag,fg,us,uy,(read y).mpr ⟨(un y).mpr ⟨Y,yu,hy⟩,i,p,x.fn,x.pt,g,u,ip,tag,fg,us,uy⟩⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨_,_,_,_,_,z,_,_,_,_,_,zw⟩ := value o ow
  obtain_dep ⟨b,bw,min⟩ := KP.mem_minimal_exists_d k ⟨z,zw⟩
  obtain_dep ⟨_,i,p,f,s,g,u,ip,tag,fg,us,ub⟩ := (read b).mp bw
  obtain ⟨iw,pd⟩ := fn.bound_l ip
  obtain_dep ⟨l,il,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨q,h,t,j',v,d,lq,tag',hj,vt,vd,dw⟩ := value l lw
  obtain_dep ⟨x,px⟩ := (raw.domain p).mp pd
  obtain_dep ⟨y,qy⟩ := (raw.domain q).mp (fn.bound_l lq).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M px tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qy tag'
  have step := (raw.test_l qy px).mp (desc i l p q il ip lq)
  exact min d dw (dj_gap_back_l Z src dst room commute step hj fg vt us vd ub)

omit src dst room commute raw fn desc in
/-- 给任一源的恒等分解实例化交换图。于是反证必用到后图遗漏的坐标。 -/
theoremₛ Dj_gap_bad_d.omits_l (bad : Dj_gap_bad_d ω η X r w C)
    (map : Ra_delta_map_d k B V j)
    (sub : ∀ ⦃b d⦄, Rd_entry_d b d r → M.mem b X ∧ Rd_entry_d b d j) :
    ∃ s, M.mem s C ∧ ¬ ∃ x, Rd_entry_d x s j := by
  obtain_dep ⟨D,E,h,f,down,points⟩ := dj_gap_bad_iff_l.mp bad
  obtainₛ A,add := ⟪X ∪ {X}⟫
  obtain_dep ⟨σ,ff,read⟩ := fn0_identity_l k A
  have id : Ra_delta_map_d k A A σ := by
    refine ⟨⟨fn0_function_l k ff,?_⟩,?_⟩
    · exact fun x y z xz yz => ((read _ _).mp xz).2.trans ((read _ _).mp yz).2.symm
    · intro n φ _ cl ρ τ par
      exact Formula.closed_env_l φ cl (funext fun i => ((read _ _).mp (par i)).2)
  have inc : M.MemberSubset X A := fun x hx => (add x).mpr (.inl hx)
  have ax := (add X).mpr (.inr rfl)
  have comp {b d} (bd : Rd_entry_d b d r) : ∃ y, Rd_entry_d b y σ ∧ Rd_entry_d y d j :=
    ⟨b,(read b b).mpr ⟨inc _ (sub bd).1,rfl⟩,(sub bd).2⟩
  exact Classical.byContradiction fun none =>
    h.escape_l Z hw f down id map (fun x z => ⟨X,ax,x.graph,z.graph⟩) @comp inc points fun s sc =>
      Classical.byContradiction fun miss => none ⟨s,sc,miss⟩

end YesMetaZFC.SetTheory.InnerModel
