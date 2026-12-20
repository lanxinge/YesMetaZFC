import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateLos

/-! # 首个遗漏处的常值嵌入

常值图同时读遍所有支撑。取函数的值域作界，商中每一个点都落入某个常值像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {Ξ ω R η L a X Y N r c T S F J b d s t : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X Ξ r

section
variable (e : Extensional M)

private set_predicate Dj_every_d / dj_every_m (U V H) in M using e :=
  ⟪∀ i ∈ U, ∀ j ∈ V, rd_entry0_sat_l(i,j,H)⟫

private set_predicate Dj_some_d / dj_some_m (U V H) in M using e :=
  ⟪∃ i ∈ U, ∃ j ∈ V, rd_entry0_sat_l(i,j,H)⟫

private theoremₛ dj_every_delta_l {n} (U V H : Term n) : (dj_every_m U V H).IsDelta0 :=
  .forallMem _ (.forallMem _ (rd_entry0_delta_l ..))

private theoremₛ dj_some_delta_l {n} (U V H : Term n) : (dj_some_m U V H).IsDelta0 :=
  .existsMem _ (.existsMem _ (rd_entry0_delta_l ..))

set_predicate Dj_gap_value_d / dj_gap_value_m (η X Ξ r F b t) in M using e :=
  ⟪∃ v ∈ η, ∃ δ, rd_entry0_sat_l(v,δ,r) ∧ ∃ f ∈ Ξ, Fn0_d(v,X,f) ∧ rs_const_sat_l(v,b,f) ∧
    ∃ ξ ∈ δ, Dj_realize_d(F,f,ξ,t)⟫

set_predicate Dj_gap_principal_d / dj_gap_principal_m (η X Ξ r T F J) in M using e :=
  ⟪Fn0_d(X,T,J) ∧ ∀ b t, rd_entry0_sat_l(b,t,J) ↔ b ∈ X ∧ Dj_gap_value_d(η,X,Ξ,r,F,b,t)⟫

end

section
variable (m : Dj_family_d k R η L a X N r Ξ) (q : Dj_gap_quot_d k η X Ξ r c T S F)
  {x y : Rep} {P : M.Domain → M.Domain → Prop}
include m

/-- 全矩形上成立的关系在任意两个目标坐标上命中。 -/
theoremₛ Dj_family_d.all_l (h : ∀ i, M.mem i x.dom → ∀ j, M.mem j y.dom →
    Dj_apply_d x.fn y.fn P i j) : x.test y P := by
  have cl := m.closed
  obtain_dep ⟨U,ul,sq⟩ := ja_prod_l k cl (m.low _ x.low) (m.low _ y.low)
  obtain_dep ⟨V,_,uv⟩ := m.inject.1.2.2 U ul
  have full : Dj_every_d x.dom y.dom U := by
    intro i ix j jy
    obtain_dep ⟨p,tag⟩ := I.total i j
    exact ⟨p,tag,(sq p).mpr ⟨i,ix,j,jy,tag⟩⟩
  have hit : Dj_every_d x.image y.image V := by
    transferₛ from full via m.delta using [x.move,y.move,uv,dj_every_delta_l]
  refine ⟨U,V,uv,hit _ x.index _ y.index,?_⟩
  rintro i j ⟨p,tag,pu⟩
  obtain_dep ⟨i',ix,j',jy,tag'⟩ := (sq p).mp pu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' tag
  exact h _ ix _ jy

/-- 已命中的表在原矩形中非空。这里不需要两个目标坐标各自有原像。 -/
theoremₛ Dj_family_d.some_l (test : x.test y P) :
    ∃ i j, Dj_apply_d x.fn y.fn P i j := by
  obtain_dep ⟨U,V,uv,hit,read⟩ := test
  have yes : Dj_some_d x.image y.image V := ⟨x.pt,x.index,y.pt,y.index,hit⟩
  have low : Dj_some_d x.dom y.dom U := by
    transferₛ from yes via m.delta using [x.move,y.move,uv,dj_some_delta_l]
  obtain_dep ⟨i,_,j,_,ij⟩ := low
  exact ⟨i,j,read ij⟩

include q

theoremₛ Dj_gap_quot_d.const_iff_l (bs : Dj_gap_value_d η X Ξ r F b s)
    (dt : Dj_gap_value_d η X Ξ r F d t) : s = t ↔ b = d := by
  obtain_dep ⟨v,ve,δ,mv,f,fx,fn,cf,ξ,xd,fs⟩ := bs
  obtain_dep ⟨u,ue,γ,mu,g,gx,gn,cg,ζ,zg,gt⟩ := dt
  let x : Rep := ⟨v,δ,f,ξ,ve,mv,xd,fx,fn⟩
  let y : Rep := ⟨u,γ,g,ζ,ue,mu,zg,gx,gn⟩
  refine (q.equal (x := x) (y := y) fs gt).trans ⟨fun h => ?_,fun eq => ?_⟩
  · obtain_dep ⟨i,j,b',d',ib,jd,eq⟩ := m.some_l Z h
    exact (fn0_function_l k fn).1.2 i b' b ib (cf i (fn.bound_l ib).1) ▸
      (fn0_function_l k gn).1.2 j d' d jd (cg j (gn.bound_l jd).1) ▸ eq
  · exact m.all_l Z fun i iv j ju => ⟨b,d,cf i iv,cg j ju,eq⟩

theoremₛ Dj_gap_quot_d.principal_l : ∃ J, Dj_gap_principal_d η X Ξ r T F J := by
  obtain_dep ⟨v,ve⟩ := m.limit.2.1
  obtain_dep ⟨u,ue,lu,_⟩ := m.raise ve
  obtain_dep ⟨δ,G,w⟩ := m.window ue lu
  obtainₛ (point) J,fn,read := ⟪b ∈ X ↦ t ∈ T | Dj_gap_value_d(η,X,Ξ,r,F,b,t)⟫ using I
  case value =>
    intro b bx
    obtain_dep ⟨x,_,cx⟩ := m.constant_l Z ue w.move w.ne bx
    obtain_dep ⟨s,st,xs⟩ := q.total x
    have bs : Dj_gap_value_d η X Ξ r F b s :=
      ⟨x.dom,x.low,x.image,x.move,x.fn,x.member,x.graph,cx,x.pt,x.index,xs⟩
    exact ⟨s,st,bs,fun t bt => (q.const_iff_l Z m bs bt).mpr rfl⟩
  exact ⟨J,fn0_of_function_l k fn,read⟩

namespace Dj_gap_principal_d
variable (h : Dj_gap_principal_d η X Ξ r T F J)
include h

theoremₛ inject_l : M.IsSetInjectionFromTo I J X T := by
  refine ⟨fn0_function_l k h.1,fun x y b xb yb => ?_⟩
  exact (q.const_iff_l Z m ((h.2 _ _).mp xb).2 ((h.2 _ _).mp yb).2).mp rfl

/-- 所有支撑上的常值代表都给出同一个点。 -/
theoremₛ at_l (bs : Rd_entry_d b s J) (cx : Rs_const_d x.dom b x.fn) :
    Dj_realize_d F x.fn x.pt s := by
  obtain_dep ⟨d,_,xd⟩ := q.total x
  have bd : Dj_gap_value_d η X Ξ r F b d :=
    ⟨x.dom,x.low,x.image,x.move,x.fn,x.member,x.graph,cx,x.pt,x.index,xd⟩
  exact (q.const_iff_l Z m bd ((h.2 b s).mp bs).2).mpr rfl ▸ xd

local_alias "Q" => smdl_structure_l I (R := S) q.model.2.1
variable {n : Nat} (ρ : Env M n) (σ : Env Q n)
  (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i).val J)
include par

/-- 常值嵌入保持有界真值。参数在同一坐标读出后，任一命中行均可还原原赋值。 -/
theoremₛ delta_l {φ : Formula 1 n} (d : φ.IsDelta0) (cl : φ.FreeClosed) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  obtain_dep ⟨v,ve⟩ := m.limit.2.1
  obtain_dep ⟨u,ue,lu,_⟩ := m.raise ve
  obtain_dep ⟨δ,G,w⟩ := m.window ue lu
  obtain_dep ⟨ξ,xd⟩ := w.ne
  have ex i : ∃ f, M.mem f G ∧ Rs_const_d u (ρ.bound i) f ∧ Dj_realize_d F f ξ (σ.bound i).val := by
    obtain_dep ⟨f,fx,fn,read⟩ := source_constant_l k (ja_value_closed_l K m.ordinal m.level).1
      (m.inside u ue) (h.1.bound_l (par i)).1
    have fg := (w.pool f).mpr ⟨fn,m.admit ue fx fn⟩
    have cf : Rs_const_d u (ρ.bound i) f := fun j ju => (read j _).mpr ⟨ju,rfl⟩
    let x := w.term_l Z (⟨f,ξ,fg,xd⟩ : Dj_term_m G δ) ue
    exact ⟨f,fg,cf,h.at_l Z m q (x := x) (par i) cf⟩
  obtain_dep ⟨f,rows⟩ := dj_fin_rows_l ex
  have hit := q.los_l Z m d cl w ue ξ xd f (fun i => (rows i).1) σ (fun i => (rows i).2.2)
  obtain_dep ⟨j,ju,val⟩ := w.realize_l Z (w.principal_l Z xd) hit
  exact (Formula.closed_env_l φ cl (ρ := ρ) (η := ⟨ρ.bound,fun _ => j⟩) rfl).trans
    (val ρ.bound (fun i => (rows i).2.1 j ju))

end Dj_gap_principal_d
end

namespace Dj_gap_principal_d
variable (m : Dj_family_d k R η L a X N r X) (q : Dj_gap_quot_d k η X X r c T S F)
  (h : Dj_gap_principal_d η X X r T F J)
include m q h

/-- 每个 [f,s] 都是常值像 J(ran f) 的成员。 -/
theoremₛ cofinal_l (st : M.mem s T) :
    ∃ b t, Rd_entry_d b t J ∧ Rd_entry_d s t S ∧ M.CardinalLessOrEqual I b η := by
  obtain_dep ⟨x,xs⟩ := q.onto s st
  obtain_dep ⟨B,bx,ran⟩ := (ja_value_closed_l K m.ordinal m.level).1.exists_l k .range x.member x.member x.member
  obtain_dep ⟨t,_,bt⟩ := h.1.2.1 B bx
  obtain_dep ⟨y,_,cy⟩ := m.constant_l Z x.low x.move ⟨x.pt,x.index⟩ bx
  have sm := ZF.range_size_l I Z m.limit.1
    (ZF.exists_inclusionInjection Z I (m.limit.1.transitive _ x.low)) (fn0_function_l k x.graph) ran
  refine ⟨B,t,bt,(q.member xs (h.at_l Z m q (x := y) bt cy)).mpr (m.all_l Z ?_),sm⟩
  intro i ix j jy
  obtain_dep ⟨b,_,ib⟩ := x.graph.2.1 i ix
  exact ⟨b,B,ib,cy j jy,(ran b).mpr ⟨i,ib⟩⟩

local_alias "Q" => smdl_structure_l I (R := S) q.model.2.1
variable {n : Nat} (ρ : Env M n) (σ : Env Q n)
  (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i).val J)
include par

/-- 无界存在量词下的有界矩阵也双向保持。共尾性仅用于从商中反射见证。 -/
theoremₛ exists_l (φ : Delta0UnarySchema n) :
    (∃ x, M.mem x X ∧ φ.toUnarySchema.denote ρ x) ↔ ∃ y, φ.toUnarySchema.denote σ y := by
  constructor
  · rintro ⟨x,xx,val⟩
    obtain_dep ⟨y,yt,xy⟩ := h.1.2.1 x xx
    let z : Q.Domain := ⟨y,yt⟩
    exact ⟨z,(UnarySchema.denote_iff ..).mpr ((h.delta_l Z m q (ρ.push x) (σ.push z)
      (Fin.cases xy par) φ.delta0 φ.code.closed).mp ((UnarySchema.denote_iff ..).mp val))⟩
  · rintro ⟨y,yes⟩
    obtain_dep ⟨B,t,bt,yt,_⟩ := h.cofinal_l Z m q y.property
    let z : Q.Domain := ⟨t,(h.1.bound_l bt).2⟩
    let ψ := Formula.existsMem (.newest : Term (n+1))
      (pred_m φ.toUnarySchema (fun i => .bound i.succ.succ) .newest)
    have d : ψ.IsDelta0 := .existsMem _ (φ.delta0.bind_l _)
    have closed : ψ.FreeClosed := (Formula.existsMem_freeClosed ..).mpr
      ⟨rfl,pred_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩
    have read {A : Structure.{u}} (e : Env A n) b : Formula.satisfies (e.push b) ψ ↔
        ∃ x, A.mem x b ∧ φ.toUnarySchema.denote e x := by
      simp only [ψ,Formula.satisfies_existsMem_iff,pred_sat_l]
      rfl
    have tr := h.delta_l Z m q (ρ.push B) (σ.push z) (Fin.cases bt par) d closed
    obtain_dep ⟨x,xb,val⟩ := (read ρ B).mp (tr.mpr ((read σ z).mpr ⟨y,yt,yes⟩))
    exact ⟨x,ja_value_trans_l K m.level B (h.1.bound_l bt).1 x xb,val⟩

end Dj_gap_principal_d
end YesMetaZFC.SetTheory.InnerModel
