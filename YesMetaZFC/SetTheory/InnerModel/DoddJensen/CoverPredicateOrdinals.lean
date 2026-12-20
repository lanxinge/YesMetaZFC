import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicatePrincipal

/-! # 低序数的常值像

设 r(v) = δ。用 [idᵥ,ξ] 给常值像 J(v) 的成员编号。即使在整个商的
良基性尚未确定时，这个成员结构也已经具有唯一的传递坍塌 δ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r c T S F J v δ t f : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X r

private set_predicate Dj_row_hit_d / dj_row_hit_m (D B v E P) in M :=
  ⟪∀ i ∈ D, ∀ j ∈ B, rd_entry0_sat_l(i,j,E) → ∃ l ∈ v, rd_entry0_sat_l(i,l,P)⟫

private theoremₛ dj_row_hit_delta_l {n} (D B v E P : Term n) : (dj_row_hit_m D B v E P).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))

private set_predicate Dj_ord_table_d / dj_ord_table_m (v E) in M :=
  ⟪∀ i ∈ v, ∀ j ∈ v, rd_entry0_sat_l(i,j,E) ↔ i ∈ j⟫

private theoremₛ dj_ord_table_delta_l {n} (v E : Term n) : (dj_ord_table_m v E).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.mem ..)))

variable (m : Dj_gap_map_d k ω R η L a X Y N r) (q : Dj_gap_quot_d k η X r c T S F)
  (ve : M.mem v η) (mv : Rd_entry_d v δ r)
  (fx : M.mem f X) (fn : Fn0_d v X f) (id : ∀ i, M.mem i v → Rd_entry_d i i f)
include m q ve mv fx fn id

/-- 恒等代表的隶属比较表就是支撑上的隶属序。 -/
private theoremₛ Dj_gap_quot_d.id_order_l {i j b d} (hi : M.mem i δ) (hj : M.mem j δ)
    (ib : Dj_realize_d F f i b) (jd : Dj_realize_d F f j d) :
    Rd_entry_d b d S ↔ M.mem i j := by
  let x : Rep := ⟨v,δ,f,i,ve,mv,hi,fx,fn⟩
  let y : Rep := ⟨v,δ,f,j,ve,mv,hj,fx,fn⟩
  obtain_dep ⟨E,H,_,eh,read,hit⟩ := m.compare_l Z x y (.inr rfl)
  have ord : Dj_ord_table_d v E := fun l lv n nv =>
    (read l n).trans (dj_apply_iff_l fn fn (id l lv) (id n nv) M.mem)
  have ord' : Dj_ord_table_d δ H := by
    transferₛ from ord via m.delta using [mv,eh,dj_ord_table_delta_l]
  exact (q.member (x := x) (y := y) ib jd).trans (hit.trans (ord' i hi j hj))

namespace Dj_gap_principal_d
variable (h : Dj_gap_principal_d η X r T F J) (vt : Rd_entry_d v t J)
include h vt

/-- 只取代表函数落入 v 的那部分图。它是低矩形上的表，所以可由 r 搬运。 -/
private theoremₛ id_onto_l {b} (bt : M.mem b T) (edge : Rd_entry_d b t S) :
    ∃ ξ, M.mem ξ δ ∧ Dj_realize_d F f ξ b := by
  obtain_dep ⟨x,xb⟩ := q.onto b bt
  obtain_dep ⟨y,_,cy⟩ := m.constant_l Z x.low x.move ⟨x.pt,x.index⟩ (h.1.bound_l vt).1
  have yt := h.at_l Z m q (x := y) vt cy
  obtain_dep ⟨E,H,_,eh,read,hit⟩ := m.compare_l Z x y (.inr rfl)
  have pos := hit.mp ((q.member xb yt).mp edge)
  have lim := m.limit_l Z
  obtain_dep ⟨u,ue,lu,du,vu⟩ := ja_inner_limit_pair_l Z lim m.source m.height x.low ve
  have cl := (ja_value_closed_l K m.ordinal m.level).1
  have dx := ja_value_ordinals_l K m.ordinal m.level _ (m.above _ x.low)
  obtain_dep ⟨Q,qx,prod⟩ := ja_prod_l k cl dx (h.1.bound_l vt).1
  let g := x.fn
  obtainₛ P,cut := ⟪p ∈ Q | p ∈ g⟫
  have px := (cl.with_pred_l k x.member).2 Q qx P (ra_cut_iff_l.mpr cut)
  have pl := m.old ue px (.inr fun p hp => by
    obtain_dep ⟨i,ix,l,lv,tag⟩ := (prod p).mp ((cut p).mp hp).1
    exact ⟨i,lu.1.transitive _ du i ix,l,lu.1.transitive _ vu l lv,tag⟩)
  obtain_dep ⟨P',_,pp⟩ := m.inject.1.2.2 P pl
  have row : Dj_row_hit_d x.dom y.dom v E P := by
    intro i ix j jy ij
    obtain_dep ⟨l,d,il,jd,ld⟩ := (read i j).mp ij
    have lv : M.mem l v := (fn0_function_l k y.graph).1.2 j d v jd (cy j jy) ▸ ld
    obtain_dep ⟨p,tag,pg⟩ := il
    exact ⟨l,lv,p,tag,(cut p).mpr ⟨(prod p).mpr ⟨i,ix,l,lv,tag⟩,pg⟩⟩
  have row' : Dj_row_hit_d x.image y.image δ H P' := by
    transferₛ from row via m.delta using [x.move,y.move,mv,eh,pp,dj_row_hit_delta_l]
  obtain_dep ⟨ξ,xd,atξ⟩ := row' _ x.index _ y.index pos
  let z : Rep := ⟨v,δ,f,ξ,ve,mv,xd,fx,fn⟩
  have same : x.test z Eq := by
    refine ⟨P,P',pp,atξ,?_⟩
    rintro i l ⟨p,tag,hp⟩
    obtain ⟨pq,pg⟩ := (cut p).mp hp
    obtain_dep ⟨i',_,l',lv,tag'⟩ := (prod p).mp pq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨l,l,⟨p,tag,pg⟩,id l lv,rfl⟩
  obtain_dep ⟨d,_,zd⟩ := q.total z
  exact ⟨ξ,xd,((q.equal xb zd).mpr same).symm ▸ zd⟩

omit fx fn id in
/-- 商点 J(v) 下方的隶属结构同构于 r(v)。空序数也适用。 -/
theoremₛ ordinal_l :
    ∃ B H, (∀ b, M.mem b B ↔ M.mem b T ∧ Rd_entry_d b t S) ∧ Wc_iso_d B S δ H := by
  have vx := (h.1.bound_l vt).1
  obtain_dep ⟨f,fx,inj,id⟩ := ja_inclusion_l Z m.ordinal m.level vx vx (fun _ hi => hi)
  have fn := (fn0_of_function_l k inj.1).mono_target_l (ja_value_trans_l K m.level v vx)
  have ord {i j b d} := q.id_order_l Z m ve mv fx fn id (i := i) (j := j) (b := b) (d := d)
  have ov := (m.limit_l Z).1.mem ve
  have od : M.IsOrdinal δ := by transferₛ from ov via m.delta using [mv] reading KP.ord0_sat_l
  obtainₛ B,cut := ⟪b ∈ T | rd_entry0_sat_l(b,t,S)⟫
  obtainₛ H,map,read := ⟪b ∈ B ↦ i ∈ δ | i ∈ δ ∧ Dj_realize_d(F,f,i,b)⟫ using I
  case total =>
    intro b bb
    obtain ⟨bt,edge⟩ := (cut b).mp bb
    exact h.id_onto_l Z m q ve mv fx fn id vt bt edge
  case unique =>
    rintro b _ i j ⟨hi,ib⟩ ⟨hj,jb⟩
    have irr : ¬ Rd_entry_d b b S := fun e => KP.mem_irrefl_d k i ((ord hi hi ib ib).mp e)
    rcases KP.ordinal_trichotomy_l k (od.mem hi) (od.mem hj) with eq | lt | gt
    · exact eq
    · exact (irr ((ord hi hj ib jb).mpr lt)).elim
    · exact (irr ((ord hj hi jb ib).mpr gt)).elim
  refine ⟨B,H,cut,od.transitive,fn0_of_function_l k map,?_,?_,?_⟩
  · intro i hi
    let x : Rep := ⟨v,δ,f,i,ve,mv,hi,fx,fn⟩
    obtain_dep ⟨b,bt,ib⟩ := q.total x
    obtain_dep ⟨y,_,cy⟩ := m.constant_l Z ve mv ⟨i,hi⟩ vx
    have yt := h.at_l Z m q (x := y) vt cy
    have edge := (q.member ib yt).mpr (m.all_l Z fun j jv l ly => ⟨j,v,id j jv,cy l ly,jv⟩)
    have bb := (cut b).mpr ⟨bt,edge⟩
    exact ⟨b,bb,(read b i).mpr ⟨bb,hi,ib⟩⟩
  · intro b _ d _ i hi bi di
    let x : Rep := ⟨v,δ,f,i,ve,mv,hi,fx,fn⟩
    exact (q.equal (x := x) (y := x) ((read _ _).mp bi).2.2 ((read _ _).mp di).2.2).mpr
      ((m.ext_iff_l Z x x).mpr fun _ => Iff.rfl)
  · intro b _ d _ i hi j hj bi dj
    exact ord hi hj ((read b i).mp bi).2.2 ((read d j).mp dj).2.2

end Dj_gap_principal_d
end YesMetaZFC.SetTheory.InnerModel
