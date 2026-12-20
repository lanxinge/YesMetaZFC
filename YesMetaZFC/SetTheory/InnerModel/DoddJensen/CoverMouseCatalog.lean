import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseOrderType
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFamily
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSpan

/-! # 由第 ω 站的单个参数确定可数序型列

N 是实际迭代的临界列。其余数据由该站的一个六元组指定，依次为
载体、规范序、解释器、程序等级、生成界和根参数。即使允许任意六元组，
每个六元组也至多给出一条序型列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d X U b A J N p C D c η : M.Domain}

section
variable (k : M.Models KP)

set_predicate Dj_omega_column_d / dj_omega_column_m (ω d X U b A J N) in M using k,k.1 :=
  ⟪Dj_iterate_d(d,X,U,ω,b,A,J) ∧ Fn0_d(ω,b,N) ∧
    ∀ i ∈ ω, ∃ z ∈ b, rd_entry0_sat_l(i,z,N) ∧ ∃ Y V, Dj_iterate_d(d,X,U,i,z,Y,V)⟫

set_predicate Dj_catalog_d / dj_catalog_m (ω b A J N p C) in M using k,k.1 :=
  ⟪∃ W ∈ A, ∃ L ∈ A, ∃ H ∈ A, ∃ n ∈ A, ∃ s ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ v ∈ A,
    Rd_triple_d(r,W,L,H) ∧ Rd_triple_d(v,n,s,q) ∧ kpair0_sat_l(p,r,v) ∧
    ∃ P, Ra_finite_ops_d(ω,b,J,W,A,L,H,P) ∧ Ra_mspan_d(W,P,n,s,q,N,ω,C)⟫

set_predicate Dj_enum_seq_d / dj_enum_seq_m (ω N C c) in M using k,k.1 :=
  ⟪∀ i ∈ ω, ∃ z x f, rd_entry0_sat_l(i,z,N) ∧ rd_entry0_sat_l(i,x,c) ∧ Dj_trace_enum_d(z,C,x,f)⟫

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_omega_column_d.unique_l {a B V L} (h : Dj_omega_column_d k ω d X U b A J N)
    (g : Dj_omega_column_d k ω d X U a B V L) : b = a ∧ A = B ∧ J = V ∧ N = L := by
  obtain ⟨rfl,rfl,rfl⟩ := h.1.unique_l Z g.1
  refine ⟨rfl,rfl,rfl,h.2.1.ext_l Z.1 g.2.1 ?_⟩
  intro i iw
  obtain_dep ⟨x,_,ix,_,_,r⟩ := h.2.2 i iw
  obtain_dep ⟨y,_,iy,_,_,s⟩ := g.2.2 i iw
  exact ⟨y,(r.unique_l Z s).1 ▸ ix,iy⟩

include Z in
theoremₛ Dj_catalog_d.unique_l (h : Dj_catalog_d ω b A J N p C)
    (g : Dj_catalog_d ω b A J N p D) : C = D := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,t,_,f,c⟩ := h
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a',b',t',_,f',d⟩ := g
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M t t'
  obtain ⟨rfl,rfl,rfl⟩ := a.unique_l a'
  obtain ⟨rfl,rfl,rfl⟩ := b.unique_l b'
  obtain rfl := f.unique_l Z.1 f'
  exact Z.1.eq_of_same_members C D fun x =>
    ⟨c.mono_l d (fun _ v => v) x,d.mono_l c (fun _ v => v) x⟩

include Z in
theoremₛ dj_catalog_pack_l {W L H n s q P}
    (cl : Rd_closed_d A) (wa : M.mem W A) (la : M.mem L A) (ha : M.mem H A)
    (na : M.mem n A) (sa : M.mem s A) (qa : M.mem q A)
    (ops : Ra_finite_ops_d ω b J W A L H P) (h : Ra_mspan_d W P n s q N ω C) :
    ∃ p, M.mem p A ∧ Dj_catalog_d ω b A J N p C := by
  obtain_dep ⟨u,ua,lh⟩ := cl.pair_l k la ha
  obtain_dep ⟨r,ra,wu⟩ := cl.pair_l k wa ua
  obtain_dep ⟨t,ta,sq⟩ := cl.pair_l k sa qa
  obtain_dep ⟨v,va,nt⟩ := cl.pair_l k na ta
  obtain_dep ⟨p,pa,rv⟩ := cl.pair_l k ra va
  exact ⟨p,pa,W,wa,L,la,H,ha,n,na,s,sa,q,qa,r,ra,v,va,⟨u,lh,wu⟩,⟨t,sq,nt⟩,rv,P,ops,h⟩

end YesMetaZFC.SetTheory.InnerModel
