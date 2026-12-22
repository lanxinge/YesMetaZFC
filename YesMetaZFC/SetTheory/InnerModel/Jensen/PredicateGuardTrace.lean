import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSourceTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.Model.SetTheory.Internal.InputSlots
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneMaskReading

/-! # 对有界矩阵逐槽添加条件

原有界根为 q。第 i 个约束只在 i 没有被原存在前缀绑定时加入，
实参位置为 i、V(i)、d。每步记录有界根，故可在较小的传递集中核验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (l : M.Models KP) in
set_predicate Sbc_link_d / sbc_link_m (U C D V d m F i a b) in M using l,l.1 :=
  ⟪(i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(a,b)) ∨
    (i ∉ D ∧ ∃ j ∈ d, rd_entry0_sat_l(i,j,V) ∧ ∃ r ∈ m,
      Sbc_hit_d(C,F,r,i,j,d) ∧ Sb_and0_d(U,F,b,a,r))⟫

variable (l : M.Models KP) in
set_predicate Sbc_trace_d / sbc_trace_m (U ω C D V d m F q H) in M using l,l.1 :=
  ⟪∀ z ∈ H, ∃ i ∈ ω, ∃ a ∈ m, kpair0_sat_l(z,i,a) ∧
    ((num0_sat_l[0] (i) ∧ Formula.satisfies_extensionalEq_iff_eq(a,q)) ∨
     ∃ j ∈ i, ∃ s ∈ m, KP.succ0_sat_l(i,j) ∧ rd_entry0_sat_l(j,s,H) ∧
       Sbc_link_d(U,C,D,V,d,m,F,j,s,a))⟫

theoremₛ sbc_link_delta_l {n} (U C D V d m F i a b : Term n) :
    (sbc_link_m U C D V d m F i a b).IsDelta0 :=
  .disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (sbc_hit_delta_l ..) (sb_and0_delta_l ..))))))

theoremₛ sbc_trace_delta_l {n} (U ω C D V d m F q H : Term n) :
    (sbc_trace_m U ω C D V d m F q H).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj
    (.conj (num0_delta_l ..) (.atom ..)) (.existsMem _ (.existsMem _
      (.conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..) (sbc_link_delta_l ..)))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} (hw : M.IsOmega ω) (tr : M.TransitiveSet U)
    (cl : Rd_closed_d U) (wu : M.MemberSubset ω U)

include hw tr cl wu in
theoremₛ sbc_program_mem_l (form : Sfm_d I ω m F) (rm : M.mem r m) : M.mem F U := by
  obtain_dep ⟨a,tag⟩ := I.total F r
  have ha : Sformula_d I ω a m F r := ⟨tag,form,rm⟩
  exact (tag.mem_l M tr (rd_sformula_mem_l Z hw cl wu ha)).1

variable (sheet : Sbc_sheet_d k U C φ) (dw : M.mem d ω)
include hw tr cl wu sheet dw

theoremₛ Sbc_trace_d.extend_l (form : Sfm_d I ω m F)
    (trace : Sbc_trace_d k U ω C D V d m F q H) (g : Sbuild_d I ω m F n G r) :
    Sbc_trace_d k U ω C D V d n G q H := by
  have gu := sbc_program_mem_l Z hw tr cl wu g.program g.root
  have ow := hw.isOrdinal k
  have mu := ow.transitive m form.1
  intro z zh
  obtain_dep ⟨i,iw,a,am,tag,body⟩ := trace z zh
  refine ⟨i,iw,a,g.span a am,tag,body.imp_right ?_⟩
  rintro ⟨j,ji,s,sm,succ,h,link⟩
  refine ⟨j,ji,s,g.span s sm,succ,h,link.imp_right ?_⟩
  rintro ⟨jd,l,ld,jl,t,tm,hit,join⟩
  have fu := sbc_program_mem_l Z hw tr cl wu form am
  have tu := wu t (mu t tm)
  have ju := wu j (ow.transitive _ iw j ji)
  have lu := wu l (ow.transitive _ dw l ld)
  have code := (sheet fu tu ju lu (wu d dw)).mp hit
  exact ⟨jd,l,ld,jl,t,g.span t tm,(sheet gu tu ju lu (wu d dw)).mpr (code.extend_l I g),
    (sb_and0_read_l tr gu).mpr (((sb_and0_read_l tr fu).mp join).extend_l I g)⟩

omit hw tr cl wu sheet dw in
theoremₛ Sbc_trace_d.push_l (trace : Sbc_trace_d k U ω C D V d m F q H)
    (is' : M.SuccessorOf j i) (jw : M.mem j ω) (am : M.mem a m) (rm : M.mem r m)
    (edge : Rd_entry_d i a H) (link : Sbc_link_d k U C D V d m F i a r)
    (tag : KPair_d M z j r) (ins : ∀ x, M.mem x G ↔ M.mem x H ∨ x = z) :
    Sbc_trace_d k U ω C D V d m F q G := by
  intro x xg
  rcases (ins x).mp xg with xh | rfl
  · obtain_dep ⟨v,vw,t,tm,code,body⟩ := trace x xh
    refine ⟨v,vw,t,tm,code,body.imp_right ?_⟩
    rintro ⟨n,nv,y,ym,add,⟨p,ny,ph⟩,test⟩
    exact ⟨n,nv,y,ym,add,⟨p,ny,(ins p).mpr (.inl ph)⟩,test⟩
  · obtain_dep ⟨p,ia,ph⟩ := edge
    exact ⟨j,jw,r,rm,tag,.inr ⟨i,is'.predecessor_mem,a,am,is',⟨p,ia,(ins p).mpr (.inl ph)⟩,link⟩⟩

end YesMetaZFC.SetTheory.InnerModel
