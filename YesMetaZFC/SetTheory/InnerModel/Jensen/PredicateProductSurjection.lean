import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInverseTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 可用低层集合编号的族对直积封闭
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X R j f g P i x y r A V h H D p v α η v' E U W : M.Domain}
variable {G K : M.Domain}

/-- G 在 X 中由低层 H 的一个集合满射给出。G 的元素可以任意高。 -/
def Ra_numbered_d (H X G : M.Domain) : Prop :=
  M.mem G X ∧ ∃ D f, M.mem D H ∧ M.mem f X ∧ Fn0_d D G f ∧
    ∀ y, M.mem y G → ∃ i, Rd_entry_d i y f

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 逐坐标合并两个枚举。用有界分离在两份直积之间构造真实的满射图。 -/
theoremₛ Ra_numbered_d.prod_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ch : Rd_closed_d H) (sub : M.MemberSubset H X)
    (left : Ra_numbered_d H X G) (right : Ra_numbered_d H X U) :
    ∃ V, M.IsCartesianProduct I V G U ∧ Ra_numbered_d H X V := by
  haveₛ⟨gx,D,f,dh,fx,fn,onto⟩ := left
  haveₛ⟨ux,E,g,eh,hx,gn,full⟩ := right
  have cx := (ja_value_closed_l K oa lx).1
  have dx := sub _ dh
  have ex := sub _ eh
  haveₛ⟨P,ph,domain⟩ := ja_prod_l k ch dh eh
  haveₛ⟨V,vx,range⟩ := ja_prod_l k cx gx ux
  haveₛ⟨W,wx,rel⟩ := ja_prod_l k cx (sub _ ph) vx
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ set! (r D E G U P V f g) ⟪∃ p ∈ P, ∃ v ∈ V, ⌜kpair0_m⌝ₚ(r,p,v) ∧
      ∃ i ∈ D, ∃ j ∈ E, ⌜kpair0_m⌝ₚ(p,i,j) ∧ ∃ x ∈ G, ∃ y ∈ U,
      ⌜kpair0_m⌝ₚ(v,x,y) ∧ ⌜rd_entry0_m⌝ₚ(i,x,f) ∧ ⌜rd_entry0_m⌝ₚ(j,y,g)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))) }
  let η := envₛ[D,E,G,U,P,V,f,g]
  have sat r : φ.toUnarySchema.denote η r ↔ ∃ p, M.mem p P ∧ ∃ v, M.mem v V ∧
      KPair_d M r p v ∧ ∃ i, M.mem i D ∧ ∃ j, M.mem j E ∧ KPair_d M p i j ∧
      ∃ x, M.mem x G ∧ ∃ y, M.mem y U ∧ KPair_d M v x y ∧ Rd_entry_d i x f ∧ Rd_entry_d j y g := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have px := sub _ ph
  haveₛ⟨R,rx,cut⟩ := ja_separation_l Z oa lx wx φ η (by rowₛ)
  have pair {p i j v x y} (ij : KPair_d M p i j) (xy : KPair_d M v x y)
      (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y g) : Rd_entry_d p v R := by
    haveₛ⟨id',xg⟩ := fn.bound_l ix
    haveₛ⟨je,yu⟩ := gn.bound_l jy
    have pp := (domain _).mpr ⟨i,id',j,je,ij⟩
    have vv := (range _).mpr ⟨x,xg,y,yu,xy⟩
    haveₛ⟨r,pv⟩ := I.total p v
    exact ⟨r,pv,(cut _).mpr ⟨(rel _).mpr ⟨p,pp,v,vv,pv⟩,(sat _).mpr
      ⟨p,pp,v,vv,pv,i,id',j,je,ij,x,xg,y,yu,xy,ix,jy⟩⟩⟩
  refine ⟨V,range,vx,P,R,ph,rx,⟨fun r h => (rel r).mp ((cut r).mp h).1,?_,?_⟩,?_⟩
  · intro p pp
    haveₛ⟨i,id',j,je,ij⟩ := (domain p).mp pp
    haveₛ⟨x,xg,ix⟩ := fn.2.1 i id'
    haveₛ⟨y,yu,jy⟩ := gn.2.1 j je
    haveₛ⟨v,xy⟩ := I.total x y
    exact ⟨v,(range v).mpr ⟨x,xg,y,yu,xy⟩,pair ij xy ix jy⟩
  · have read {p v} (hit : Rd_entry_d p v R) :
        ∃ i j x y, KPair_d M p i j ∧ KPair_d M v x y ∧ Rd_entry_d i x f ∧ Rd_entry_d j y g := by
      haveₛ⟨r,pv,rr⟩ := hit
      haveₛ⟨_,_,_,_,tag,i,_,j,_,ij,x,_,y,_,xy,ix,jy⟩ := (sat _).mp ((cut _).mp rr).2
      obtain ⟨rfl,rfl⟩ := I.injective pv tag
      exact ⟨i,j,x,y,ij,xy,ix,jy⟩
    intro p _ v _ v' _ pv pv'
    haveₛ⟨_,_,_,_,ij,xy,ix,jy⟩ := read pv
    haveₛ⟨_,_,_,_,ij',xy',ix',jy'⟩ := read pv'
    obtain ⟨rfl,rfl⟩ := I.injective ij ij'
    obtain rfl := (fn0_function_l k fn).1.2 _ _ _ ix ix'
    obtain rfl := (fn0_function_l k gn).1.2 _ _ _ jy jy'
    exact I.unique xy xy'
  intro v vv
  haveₛ⟨x,xg,y,yu,xy⟩ := (range v).mp vv
  haveₛ⟨i,ix⟩ := onto _ xg
  haveₛ⟨j,jy⟩ := full _ yu
  haveₛ⟨p,ij⟩ := I.total i j
  exact ⟨p,pair ij xy ix jy⟩

end YesMetaZFC.SetTheory.InnerModel
