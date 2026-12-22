import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureHierarchy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestBoolean

/-! # 固定矩阵的统一理论列

以一条长度为一、首项为零的序数列占住更新槽。输入是表的首坐标，
参数来自默认值。故同一个列号可跨不同的非空序数域和不同的参数使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

def Rth_query_d (l : M.Models KP) (ω c X t : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ ⦃a p z x⦄, M.IsOrdinal a → M.MemberSubset a X → M.mem p X → KPair_d M z x t →
    (Ra_mc_row_d l ω c X a p z ↔ M.mem x a ∧ Φ x p)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Φ : M.Domain → M.Domain → Prop}

theoremₛ rth_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
      Formula.satisfies ρ φ ↔ Φ (ρ.bound 0).val (ρ.bound 1).val) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t Φ := by
  obtain_dep ⟨a,n,F,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw pr hc
  obtain_dep ⟨z,code⟩ := sc_num_exists_l I Z hw ha.1
  have zw := sc_num_natural_l I Z hw code
  have iw := num_mem_l Z.1 hw (num 0)
  have bw := num_mem_l Z.1 hw (num 1)
  obtain_dep ⟨j,idx⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k z zw) (hw.members_areOrdinals k _ iw)
  have jw := oc_pair_natural_l I Z hw zw iw idx
  have ix := wx _ iw
  obtainₛ s,fn,cs := ⟪(v 1) ↦ (v 0)⟫ using I via ix
  have sx := rd_finite_seq_mem_l Z hw cl ix bw fn
  obtain_dep ⟨t,tx,key⟩ := cl.pair_l k (wx _ jw) sx
  refine ⟨t,tx,?_⟩
  intro α p w x oa sub px pair
  by_cases xa : M.mem x α
  · have low := oa.empty_mem_of_nonempty k ⟨x,xa⟩ (num 0)
    have sn : M.IsSetFunctionFromTo I s (v 1) α :=
      ⟨fn.1,fn.2.1,fun i h => ⟨v 0,low,(cs i _).mpr ⟨h,rfl⟩⟩⟩
    obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := α) (p := p) hw
    have row : Ra_mc_row_d k ω c X α p w ↔ Rd_entry_d x t Q := by
      rw [← tab w]
      exact ⟨fun h => ⟨w,pair,h⟩,fun ⟨u,tag,h⟩ => I.unique tag pair ▸ h⟩
    let N := smdl_structure_l I (R := R) hs.1.2.1
    let ρ : Env N 1 := ⟨fun _ => ⟨p,px⟩,fun _ => ⟨p,px⟩⟩
    have read := compile.default_read_l Z hw hs tr px ha.1 num (num 1) fn ρ
      (fun i : Fin 0 => i.elim0) rfl ⟨x,sub x xa⟩
    exact row.trans ((tab.section_l Z hw key bw sn iw idx code ha).trans
      (and_congr_right fun _ => read.trans (spec _)))
  · refine iff_of_false ?_ (fun h => xa h.1)
    rintro ⟨x',t',_,_,tag,_,h,_⟩
    exact xa ((kpair_injective_l M tag pair).1 ▸ h)

theoremₛ Rth_query_d.base_l {l : M.Models KP} (query : Rth_query_d l ω c X t Φ)
    (base : Rth_base_d l ω c X θ D) (tab : Rth_at_d D a p Q)
    (oa : M.IsOrdinal a) (sub : M.MemberSubset a X) :
    Rd_entry_d x t Q ↔ M.mem x a ∧ Φ x p := by
  obtain ⟨_,px,_,read⟩ := base.read_l.mp tab
  constructor
  · rintro ⟨z,tag,zq⟩
    exact (query oa sub px tag).mp ((read z).mp zq)
  · intro h
    obtain_dep ⟨z,tag⟩ := (kp_pair_l l).total x t
    exact ⟨z,tag,(read z).mpr ((query oa sub px tag).mpr h)⟩

theoremₛ Rd_quad_d.closed_l (l : M.Models KP) (cl : Rd_closed_d X)
    (px : M.mem p X) (bx : M.mem b X) (qx : M.mem q X) (tx : M.mem T X)
    (code : Rd_quad_d u p b q T) : M.mem u X := by
  balance [cl, rd_opair_value_l, l.1, rd_triple_value_l] via [code]

/-- 高一级的列只作一次正的整表查询。缺表和一条阴性答案严格区分。 -/
theoremₛ Rth_query_d.next_l {l : M.Models KP} (query : Rth_query_d l ω c X t Φ)
    (cl : Rd_closed_d X) (rx : M.MemberSubset ρ X)
    (next : Rth_next_d l ω c X θ D ρ G) (tab : Rth_at_d G a p Q)
    (oa : M.IsOrdinal a) (sub : M.MemberSubset a X) :
    Rd_entry_d x t Q ↔ M.mem x a ∧ ∃ b, M.mem b ρ ∧ ∃ q, M.mem q X ∧ ∃ T, M.mem T X ∧
      Rth_at_d D b q T ∧ ∃ u, Rd_quad_d u p b q T ∧ Φ x u := by
  obtain ⟨_,px,_,read⟩ := next.read_l.mp tab
  constructor
  · rintro ⟨z,tag,zq⟩
    obtain_dep ⟨b,br,q,qx,T,tx,hit,u,code,row⟩ := (read z).mp zq
    obtain ⟨xa,yes⟩ := (query oa sub (code.closed_l l cl px (rx _ br) qx tx) tag).mp row
    exact ⟨xa,b,br,q,qx,T,tx,hit,u,code,yes⟩
  · rintro ⟨xa,b,br,q,qx,T,tx,hit,u,code,yes⟩
    obtain_dep ⟨z,tag⟩ := (kp_pair_l l).total x t
    exact ⟨z,tag,(read z).mpr ⟨b,br,q,qx,T,tx,hit,u,code,
      (query oa sub (code.closed_l l cl px (rx _ br) qx tx) tag).mpr ⟨xa,yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
