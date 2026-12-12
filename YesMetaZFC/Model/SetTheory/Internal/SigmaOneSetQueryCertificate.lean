import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSetCertificate
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneSetQuery

/-! # Σ₁ 集合参数编译的有界证书

按实际程序的成员检查前缀，不在低层求值目标公式。 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Sg_bind0_d / sg_bind0_m (U n l m F V p q) in M using k, k.1 :=
  ⟪KP.succ0_sat_l(l, n) ∧ fn0_sat_l(l, m, V) ∧ rd_entry0_sat_l(n, q, V) ∧
    (∃ z ∈ l, num0_sat_l[0] (z) ∧ rd_entry0_sat_l(z, p, V)) ∧
    (∀ i ∈ n, ∃ j ∈ l, KP.succ0_sat_l(j, i) ∧ ∃ a ∈ m, ∃ b ∈ m, rd_entry0_sat_l(i, a, V) ∧
      rd_entry0_sat_l(j, b, V) ∧ Sb_at0_d[3] (U, F, b, i, a))⟫

private theorem sg_bind0_delta_l {d} (U n l m F V p q : Term d) : (sg_bind0_m U n l m F V p q).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..)))
      (.forallMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (sb_at0_delta_l ..))))))))

private theorem sg_bind0_read_l {k : M.Models KP} {U n l m F V p q : M.Domain}
    (tr : M.TransitiveSet U) (fU : M.mem F U) (nl : M.SuccessorOf l n) :
    Sg_bind0_d k U n l m F V p q ↔ Sg_bind_d (kp_pair_l k) n m F V p q := by
  simp only [Sg_bind0_d, sb_at0_read_l tr fU]
  constructor
  · rintro ⟨_, fn, nq, ⟨z, _, ze, zp⟩, rows⟩
    refine ⟨l,nl,fn0_function_l k fn,nq,⟨z,ze,zp⟩,fun i hi => ?_⟩
    obtain_dep ⟨j,jl,ij,a,_,b,_,h⟩ := rows i hi
    exact ⟨j,jl,ij,a,b,h⟩
  · rintro ⟨l', nl', fn, nq, ⟨z, ze, zp⟩, rows⟩
    have eq := Structure.SuccessorOf.eq k.1 nl' nl
    subst l'
    refine ⟨nl,fn0_of_function_l k fn,nq,⟨z,fn.input_mem_of_pairMember zp,ze,zp⟩,fun i hi => ?_⟩
    obtain_dep ⟨j,jl,ij,a,b,ia,jb,h⟩ := rows i hi
    exact ⟨j,jl,ij,a,fn.output_mem_of_pairMember ia,b,fn.output_mem_of_pairMember jb,ia,jb,h⟩

variable (k : M.Models KP) in
set_predicate Sg_query0_d / sg_query0_m (U D t n m F V W j u k₀ r q) in M using k, k.1 :=
  ⟪KP.succ0_sat_l(t, n) ∧ ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ e ∈ m,
    Sg_bset0_d(U, D, t, n, t, m, F, V, j, k₀, a) ∧ Sb_at0_d[1] (U, F, b, u, n) ∧
    Sb_and0_d(U, F, c, a, b) ∧ Sb_and0_d(U, F, e, r, c) ∧ Sg_bind0_d(U, k₀, D, m, F, W, e, q)⟫

theorem sg_query0_delta_l {d} (U D t n m F V W j u k r q : Term d) :
    (sg_query0_m U D t n m F V W j u k r q).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (sg_bset0_delta_l ..) <| .conj (sb_at0_delta_l ..) <| .conj (sb_and0_delta_l ..) <|
    .conj (sb_and0_delta_l ..) (sg_bind0_delta_l ..)

theorem sg_query0_read_l {k : M.Models KP} {U D t n m F V W j u k₀ r q : M.Domain}
    (tr : M.TransitiveSet U) (fU : M.mem F U) (nt : M.SuccessorOf t n) (kD : M.SuccessorOf D k₀) :
    Sg_query0_d k U D t n m F V W j u k₀ r q ↔ Sg_query_d (kp_pair_l k) D n m F V W j u k₀ r q := by
  simp only [Sg_query0_d, sg_bset0_read_l tr fU nt, sb_at0_read_l tr fU, sb_and0_read_l tr fU,
    sg_bind0_read_l tr fU kD]
  refine ⟨fun ⟨_,a,_,b,_,c,_,e,_,h⟩ => ⟨t,a,b,c,e,nt,h⟩,?_⟩
  rintro ⟨t',a,b,c,e,nt',test,hb,⟨x,y,hx,hy,hc⟩,body,bind⟩
  have eq := Structure.SuccessorOf.eq k.1 nt' nt
  subst t'
  have em : M.mem e m := by
    obtain_dep ⟨_,_,fn,_,⟨_,_,ze⟩,_⟩ := bind
    exact fn.output_mem_of_pairMember ze
  obtain_dep ⟨h,s,v,w,o,p,trace,hs,hv,hw,ho,hp,⟨i,j,hi,hj,ha⟩⟩ := test
  exact ⟨nt,a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,c,hc.row_mem_l tr fU,e,em,
    ⟨h,s,v,w,o,p,trace,hs,hv,hw,ho,hp,i,j,hi,hj,ha⟩,hb,⟨x,y,hx,hy,hc⟩,body,bind⟩

end YesMetaZFC.SetTheory.Internal
