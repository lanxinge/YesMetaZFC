import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderAddress
import YesMetaZFC.SetTheory.Descriptive.Game.RealDependentChoice
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum
import YesMetaZFC.SetTheory.InnerModel.HOD.BracketChoice
open scoped YesMetaZFC.Tactic.Slim

/-! # 由实数选择恢复相对构造模型中的完整 DC

在给定状态后，每个实参数只保留最小定义码给出的后继。
用实数的不同标签编码初始历史和一次追加。所有解码对的最小闭包是
单值的，因为其中具有唯一解码的那些对本身也包含初值并对追加封闭。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate Ld_pick_d / ld_pick_m (S X R x u y) in M using J :=
  ⟪∃ p V, KPair_d(p,S,u) ∧ (∀ v, v ∈ V ↔ v ∈ X ∧ Rd_entry_d(x,v,R)) ∧ Hb_pick_d(p,V,y)⟫

set_predicate Ld_edge_d / ld_edge_m (B K o S X R p x q y) in M using J :=
  ⟪∃ u ∈ B, Mc_addr_d(B,K,q,o,p,u,o,o) ∧ Ld_pick_d(S,X,R,x,u,y)⟫

set_predicate Ld_closed_d / ld_closed_m (B K o S X R e a T) in M using J :=
  ⟪Rd_entry_d(e,a,T) ∧ ∀ p ∈ B, ∀ x ∈ X, Rd_entry_d(p,x,T) →
    ∀ q ∈ B, ∀ y ∈ X, Ld_edge_d(B,K,o,S,X,R,p,x,q,y) → Rd_entry_d(q,y,T)⟫

set_predicate Ld_hit_d / ld_hit_m (B K o S X R e a p x) in M using J :=
  ⟪∀ T, Ld_closed_d(B,K,o,S,X,R,e,a,T) → Rd_entry_d(p,x,T)⟫

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω B K z o S X R e a : M.Domain} (base : Baire_d I ω B) (pair : Npair_d I ω K)
    (start : Mc_addr_d I B K e z z z z z) (diff : z ≠ o) (he : M.mem e B) (ha : M.mem a X)
local_alias "hit" => Ld_hit_d I B K o S X R e a
local_alias "edge" => Ld_edge_d I B K o S X R

theoremₛ Ld_pick_d.valid_l {x u y} (h : Ld_pick_d I S X R x u y) :
    M.mem y X ∧ Rd_entry_d x y R := h.elim fun _ h => h.elim fun _ h => (h.2.1 y).mp h.2.2.1

theoremₛ Ld_pick_d.unique_l {x u y t} (h : Ld_pick_d I S X R x u y)
    (v : Ld_pick_d I S X R x u t) : y = t := by
  obtain ⟨p,V,su,hV,pick⟩ := h
  obtain ⟨q,W,su',hW,pick'⟩ := v
  obtain rfl := I.unique su su'
  obtain rfl := Z.1.eq_of_same_members V W fun b => (hV b).trans (hW b).symm
  exact hb_pick_unique_l I Z pick pick'

theoremₛ ld_root_l : hit e a := fun _ closed => closed.1

theoremₛ Ld_hit_d.step_l {p x q y} (h : hit p x) (hp : M.mem p B) (hx : M.mem x X)
    (hq : M.mem q B) (hy : M.mem y X) (move : edge p x q y) : hit q y :=
  fun T closed => closed.2 p hp x hx (h T closed) q hq y hy move

include he ha in
theoremₛ Ld_hit_d.cases_l {q y} (h : hit q y) :
    (q = e ∧ y = a) ∨ ∃ p x, M.mem p B ∧ M.mem x X ∧ hit p x ∧ edge p x q y := by
  letₛ U := ⟪B ∪ X⟫
  obtainₛ T,rel,read := ⟪r, t ∈ U | Ld_hit_d(B,K,o,S,X,R,e,a,r,t) ∧
    ((r = e ∧ t = a) ∨ ∃ p ∈ B, ∃ x ∈ X, Ld_hit_d(B,K,o,S,X,R,e,a,p,x) ∧ Ld_edge_d(B,K,o,S,X,R,p,x,r,t))⟫ using I
  have closed : Ld_closed_d I B K o S X R e a T := by
    refine ⟨(read e a).mpr ⟨(hU e).mpr (Or.inl he),(hU a).mpr (Or.inr ha),ld_root_l Z,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro p hp x hx px r hr t ht move
    have old := ((read p x).mp px).2.2.1
    exact (read r t).mpr ⟨(hU r).mpr (Or.inl hr),(hU t).mpr (Or.inr ht),old.step_l Z hp hx hr ht move,
      Or.inr ⟨p,hp,x,hx,old,move⟩⟩
  rcases ((read q y).mp (h T closed)).2.2.2 with root | ⟨p,hp,x,hx,old,move⟩
  · exact Or.inl root
  · exact Or.inr ⟨p,x,hp,hx,old,move⟩

include he ha base pair start diff in
theoremₛ Ld_hit_d.unique_l {q y t} (h : hit q y) (v : hit q t) : y = t := by
  letₛ U := ⟪B ∪ X⟫
  obtainₛ T,rel,read := ⟪r, x ∈ U | Ld_hit_d(B,K,o,S,X,R,e,a,r,x) ∧
    (∀ u, Ld_hit_d(B,K,o,S,X,R,e,a,r,u) → x = u)⟫ using I
  have closed : Ld_closed_d I B K o S X R e a T := by
    refine ⟨(read e a).mpr ⟨(hU e).mpr (Or.inl he),(hU a).mpr (Or.inr ha),ld_root_l Z,?_⟩,?_⟩
    · intro u hu
      rcases hu.cases_l Z he ha with ⟨_,eq⟩ | ⟨_,_,_,_,_,_,_,addr,_⟩
      · exact eq.symm
      · exact (diff (start.injective_l Z base pair addr).1).elim
    · intro p hp x hx px r hr b hb move
      obtain ⟨_,_,old,uniq⟩ := (read p x).mp px
      refine (read r b).mpr ⟨(hU r).mpr (Or.inl hr),(hU b).mpr (Or.inr hb),
        old.step_l Z hp hx hr hb move,?_⟩
      obtain ⟨c,_,addr,pick⟩ := move
      intro u hu
      rcases hu.cases_l Z he ha with ⟨rfl,_⟩ | ⟨p',x',_,_,prev,c',_,addr',pick'⟩
      · exact (diff (start.injective_l Z base pair addr).1).elim
      · obtain ⟨_,rfl,rfl,_⟩ := addr.injective_l Z base pair addr'
        obtain rfl := uniq x' prev
        exact pick.unique_l Z pick'
  exact ((read q y).mp (h T closed)).2.2.2 t v

include base in
theoremₛ lar_choice_l (dc : Dcr_d I ω B) {A} (sub : M.MemberSubset A B)
    (seed : Lar_tc_d A B S) (all : ∀ x, La_d S x) : Dc_d I ω := by
  intro X R a ha next
  obtain ⟨K,pair⟩ := npair_exists_l I Z base.1
  obtain ⟨z,o,hz,ho,diff⟩ := baire_distinct_l Z base
  obtain ⟨e,he,start⟩ := mc_addr_l Z base pair hz hz hz hz hz
  letₛ C := ⟪p ∈ B | ∃ x ∈ X, Ld_hit_d(B,K,o,S,X,R,e,a,p,x)⟫ using I
  have ec := (hC e).mpr ⟨he,a,ha,ld_root_l Z⟩
  obtainₛ (point) f,fn,read := ⟪p ∈ C ↦ x ∈ X | Ld_hit_d(B,K,o,S,X,R,e,a,p,x)⟫ using I
  case value =>
    intro p hp
    obtain ⟨_,x,hx,hit⟩ := (hC p).mp hp
    exact ⟨x,hx,hit,fun _ => hit.unique_l Z base pair start diff he ha⟩
  obtainₛ W,rel,edge := ⟪p, q ∈ C | ∃ x y, Rd_entry_d(p,x,f) ∧ Rd_entry_d(q,y,f) ∧ Rd_entry_d(x,y,R)⟫ using I
  have total p (hp : M.mem p C) : ∃ q, M.mem q C ∧ Rd_entry_d p q W := by
    obtain ⟨bp,x,hx,old⟩ := (hC p).mp hp
    obtain ⟨t,ht,xt⟩ := next x hx
    obtain ⟨u,b,α,hu,_,su,_,value⟩ := lar_real_parameter_l Z base sub seed (all t)
    letₛ V := ⟪y ∈ X | Rd_entry_d(x,y,R)⟫
    obtain ⟨y,pick⟩ := hb_pick_exists_l I Z
      ⟨t,(hV t).mpr ⟨ht,xt⟩,(ob_code_l I Z).mpr ⟨α,value⟩⟩
    obtain ⟨hy,xy⟩ := (hV y).mp pick.1
    obtain ⟨q,hq,code⟩ := mc_addr_l Z base pair ho bp hu ho ho
    have hit := old.step_l Z bp hx hq hy ⟨u,hu,code,b,V,su,hV,pick⟩
    have qc := (hC q).mpr ⟨hq,y,hy,hit⟩
    exact ⟨q,qc,(edge p q).mpr ⟨hp,qc,x,y,(read p x).mpr ⟨hp,old⟩,(read q y).mpr ⟨qc,hit⟩,xy⟩⟩
  obtain ⟨g,fg,zero,step⟩ := dc C W e (fun p h => ((hC p).mp h).1) ec total
  obtain ⟨l,fl,out⟩ := ZF.exists_compositionFunction Z I fg fn
  refine ⟨l,fl,fun i hi => (out i a).mpr ⟨(fg.2.1 i).mpr ⟨e,zero i hi⟩,e,zero i hi,
    (read e a).mpr ⟨ec,ld_root_l Z⟩⟩,?_⟩
  intro i j x y succ ix jy
  obtain ⟨_,p,ip,px⟩ := (out i x).mp ix
  obtain ⟨_,q,jq,qy⟩ := (out j y).mp jy
  obtain ⟨_,_,v,w,pv,qw,vw⟩ := (edge p q).mp (step i j p q succ ip jq)
  exact fn.1.2 p v x pv px ▸ fn.1.2 q w y qw qy ▸ vw

/-- 在每个实数集参数生成的相对并类内，完整 DC 与实数依赖选择等价。 -/
theoremₛ lar_dc_iff_real_l {ω B A} (space : Baire_d I ω B) (sub : M.MemberSubset A B) :
    (lar_model_l Z A).SatisfiesSentence Axioms.dc_axiom ↔
    (lar_model_l Z A).SatisfiesSentence Axioms.dc_real := by
  obtain ⟨S,tc⟩ := lar_tc_exists_l Z A B
  have seed : Lar_seed_d Z ω A B S := ⟨space,tc⟩
  rw [lar_model_eq_l Z seed]
  let N := la_model_l S (ZF.models_kpi_l Z)
  have zn := la_model_zf_l S Z tc.1
  obtain ⟨w,u,b,s,_,hu,hb,_,native,self⟩ := lar_native_l Z seed
  have inside : N.MemberSubset u b := fun x hx => show M.mem x.val b.val from
    hb.symm ▸ sub x.val (hu ▸ (show M.mem x.val u.val from hx))
  rw [dc_axiom_sat_l (kp_pair_l (ZF.modelsKP zn)) zn.1,dc_real_at_l zn native.1]
  exact ⟨fun dc X R a _ => dc w native.1.1 X R a,
    fun dc i hi => (native.1.1.eq_l zn.1 hi) ▸ lar_choice_l zn native.1 dc inside native.2 self⟩

/-- 只需背景 ZF + DC_ℝ。参数 A 可以是任意实数集。 -/
theoremₛ lar_dc_of_dcr_l {ω B A} (space : Baire_d I ω B) (sub : M.MemberSubset A B)
    (dc : Dcr_d I ω B) : (lar_model_l Z A).SatisfiesSentence Axioms.dc_axiom :=
  (lar_dc_iff_real_l Z space sub).mpr (lar_dc_real_of_dcr_l Z space dc A)

/-- 背景 ZFC 给出任意实数集参数生成的相对模型中的完整 DC。 -/
theoremₛ lar_dc_l (z : M.Models ZFC) {ω B A} (space : Baire_d I ω B) (sub : M.MemberSubset A B) :
    (lar_model_l Z A).SatisfiesSentence Axioms.dc_axiom :=
  (lar_dc_iff_real_l Z space sub).mpr (lar_dc_real_l z A)

/-- 给定种子及内部 ω 时直接使用任意集合上的链。 -/
theoremₛ lar_native_dc_l (z : M.Models ZFC) {A} (seed : Lar_seed_d Z ω A B S)
    (sub : M.MemberSubset A B) :
    let N := la_model_l S (ZF.models_kpi_l Z)
    let zn := la_model_zf_l S Z seed.2.1
    ∀ w : N.Domain, N.IsOmega w → Dc_d (kp_pair_l (ZF.modelsKP zn)) w := by
  intro N zn
  have dc := lar_dc_l Z z seed.1 sub
  rw [lar_model_eq_l Z seed] at dc
  exact (dc_axiom_sat_l (kp_pair_l (ZF.modelsKP zn)) zn.1).mp dc

end YesMetaZFC.SetTheory.InnerModel.Relative
