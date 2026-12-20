import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermRules

/-! # 有限项在原层上的全域性和单值性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X G p x y z : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_tm_fn_d / ra_tm_fn_m (X G p) in M using k,k.1 :=
  ⟪∀ x ∈ X, ∃ y ∈ X, Ra_tm_d(X,G,p,x,y) ∧
    ∀ z, Ra_tm_d(X,G,p,x,z) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在全部层内对象上同时归纳。复合情形的第二次调用使用第一次的实际返回值。 -/
theoremₛ ra_tm_function_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (fn : M.IsSetFunctionFromTo I G X X) :
    ∀ p, M.mem p X → Ra_tm_fn_d k X G p := by
  apply ra_tm_induction_l Z tr (Ra_tm_fn_d k X G)
  · obtainₛ D,read := ⟪p ∈ X | Ra_tm_fn_d(X,G,p)⟫
    exact ⟨D,read⟩
  · intro p px var x xx
    exact ⟨x,xx,ra_tm_var_l cl px xx var,fun _ h => (h.var_l tr var).symm⟩
  intro p a b px ax bx fa fb n hn op x xx
  have add {y} (yx : M.mem y X) (h : Ra_tm_body_d k X G a b x y n) :=
    ra_tm_build_l tr cl px xx yx op h
  have read {z} (h : Ra_tm_d k X G p x z) := h.read_l tr hn op
  match n with
  | 0 => exact ⟨a,ax,add ax rfl,fun _ h => Eq.symm (read h)⟩
  | 1 =>
    obtain_dep ⟨u,ux,hu,lu⟩ := fa x xx
    obtain_dep ⟨v,vx,hv,lv⟩ := fb x xx
    obtain_dep ⟨y,uv⟩ := I.total u v
    have yx := cl .opair u v u ux vx ux y (rd_opair_value_l Z.1 uv)
    refine ⟨y,yx,add yx ⟨u,v,hu,hv,uv⟩,fun z h => ?_⟩
    obtain_dep ⟨u',v',hu',hv',pair⟩ := read h
    obtain rfl := lu u' hu'
    obtain rfl := lv v' hv'
    exact kpair_unique_l M Z.1 uv pair
  | 2 =>
    obtain_dep ⟨u,ux,hu,lu⟩ := fa x xx
    obtain_dep ⟨y,yx,hy,ly⟩ := fb u ux
    refine ⟨y,yx,add yx ⟨u,hu,hy⟩,fun z h => ?_⟩
    obtain_dep ⟨v,hv,hz⟩ := read h
    obtain rfl := lu v hv
    exact ly z hz
  | 3 =>
    obtain_dep ⟨y,yx,xy⟩ := fn.2.2 x xx
    exact ⟨y,yx,add yx xy,fun z h => fn.1.2 x y z xy (read h)⟩
  | 4 =>
    obtain_dep ⟨y,yx,un⟩ := cl.exists_l k .union xx xx xx
    exact ⟨y,yx,add yx un,fun _ h => rd_fun_unique_l Z.1 un (read h)⟩
  | _ + 5 => omega

theoremₛ Ra_tm_d.unique_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (fn : M.IsSetFunctionFromTo I G X X) (h : Ra_tm_d k X G p x y) (g : Ra_tm_d k X G p x z) : y = z := by
  obtain ⟨px,xx,_⟩ := h.mem_l tr
  obtain_dep ⟨_,_,_,eq⟩ := ra_tm_function_l Z tr cl fn p px x xx
  exact (eq y h).symm.trans (eq z g)

variable (l : M.Models KP) in
/-- 用一个序对传入程序及其实参。非序对输入保留原值。 -/
set_predicate Ra_tm_at_d / ra_tm_at_m (X G q y) in M using l,l.1 :=
  ⟪(∃ p ∈ X, ∃ x ∈ X, kpair0_sat_l(q,p,x) ∧ Ra_tm_d(X,G,p,x,y)) ∨
    (¬ (∃ p ∈ X, ∃ x ∈ X, kpair0_sat_l(q,p,x)) ∧ Formula.satisfies_extensionalEq_iff_eq(q,y))⟫

variable (l : M.Models KP) in
set_predicate Ra_tm_graph_d / ra_tm_graph_m (X G H) in M using l,l.1,(kp_pair_l l) :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(H,X,X) ∧
    ∀ q y, rd_entry0_sat_l(q,y,H) → Ra_tm_at_d(X,G,q,y)⟫

theoremₛ Ra_tm_at_d.read_l {l : M.Models KP} {q} (h : Ra_tm_at_d l X G q y)
    (px : M.mem p X) (xx : M.mem x X) (pair : KPair_d M q p x) : Ra_tm_d l X G p x y := by
  rcases h with ⟨_,_,_,_,r,val⟩ | bad
  · obtain ⟨rfl,rfl⟩ := kpair_injective_l M r pair
    exact val
  · exact (bad.1 ⟨p,px,x,xx,pair⟩).elim

theoremₛ ra_tm_at_total_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (fn : M.IsSetFunctionFromTo I G X X) (q : M.Domain) (qx : M.mem q X) :
    ∃ y, M.mem y X ∧ Ra_tm_at_d k X G q y ∧ ∀ z, Ra_tm_at_d k X G q z → y = z := by
  by_cases good : ∃ p, M.mem p X ∧ ∃ x, M.mem x X ∧ KPair_d M q p x
  · obtain_dep ⟨p,px,x,xx,pair⟩ := good
    obtain_dep ⟨y,yx,h,eq⟩ := ra_tm_function_l Z tr cl fn p px x xx
    exact ⟨y,yx,.inl ⟨p,px,x,xx,pair,h⟩,fun z g => eq z (g.read_l px xx pair)⟩
  · refine ⟨q,qx,.inr ⟨good,rfl⟩,?_⟩
    rintro z (⟨p,px,x,xx,pair,_⟩ | h)
    · exact (good ⟨p,px,x,xx,pair⟩).elim
    · exact h.2

end YesMetaZFC.SetTheory.InnerModel
