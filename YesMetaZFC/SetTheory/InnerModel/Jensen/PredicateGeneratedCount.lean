import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermNumber
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 在任一后层中给生成壳编号

先在后层分离一级 Skolem 选值的实际偏函数图。给参数四元组编成一项，
用这一元操作读出见证，于是可命名部分对壳的全部运算封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ A X L p Q h T J : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
private set_predicate Ra_sw_edge_d / ra_sw_edge_m (A X L w) in M using l,l.1 :=
  ⟪∃ q ∈ X, ∃ v ∈ X, kpair0_sat_l(w,q,v) ∧ ∃ u ∈ X, ∃ a ∈ X, ∃ i ∈ X, ∃ s ∈ X, ∃ t ∈ X,
    kpair0_sat_l(t,i,s) ∧ rd_triple0_sat_l(q,u,a,t) ∧ Ra_sw_val0_d(A,X,L,u,a,i,s,v)⟫

private theoremₛ ja_sw_operation_l {B b V} (ob : M.IsOrdinal b) (lb : Ja_value_d V b B)
    (ab : M.mem A B) (xb : M.mem X B) (lo : M.mem L B) (wo : M.IsSetCodedWellOrder I L X) :
    ∃ J, M.mem J B ∧ M.IsSetFunction I J ∧
      ∀ q u a i s t v, M.mem q X → M.mem u X → M.mem a X → M.mem i X → M.mem s X →
        M.mem t X → M.mem v X → KPair_d M t i s → Rd_triple_d q u a t →
          Ra_sw_val_d k A X L u a i s v → Rd_entry_d q v J := by
  obtain_dep ⟨P,pb,sq⟩ := ja_prod_l k (ja_value_closed_l K ob lb).1 xb xb
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_sw_edge_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      refine .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_))
      repeat apply Formula.IsDelta0.existsMem
      exact .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (ra_sw_val0_delta_l ..)) }
  let e : Env M 3 := ⟨fun i => [A,X,L].get i,fun _ => X⟩
  have sat w : φ.denote e w ↔ Ra_sw_edge_d k A X L w := readₛ ra_sw_edge_sat_l k ..
  obtain_dep ⟨J,jb,read⟩ := ja_separation_l Z ob lb pb φ e
    (Fin.cases ab (Fin.cases xb (Fin.cases lo (fun i => i.elim0))))
  have decode q v (qv : Rd_entry_d q v J) :
      ∃ u a i s, Rd_quad_d q u a i s ∧ Ra_sw_val_d k A X L u a i s v := by
    obtain_dep ⟨w,tag,wj⟩ := qv
    obtain_dep ⟨_,_,_,_,eq,u,_,a,_,i,_,s,_,t,_,sp,tr,val⟩ := (sat w).mp ((read w).mp wj).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag eq
    exact ⟨u,a,i,s,⟨t,sp,tr⟩,(ra_sw_val0_iff_l k).mp val⟩
  refine ⟨J,jb,⟨?_,?_⟩,?_⟩
  · intro w wj
    obtain_dep ⟨q,_,v,_,tag⟩ := (sq w).mp ((read w).mp wj).1
    exact ⟨q,v,tag⟩
  · intro q v z qv qz
    obtain_dep ⟨_,_,_,_,tag,a⟩ := decode q v qv
    obtain_dep ⟨_,_,_,_,tag',b⟩ := decode q z qz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tag.unique_l tag'
    exact a.unique_l b wo
  · intro q u a i s t v qx ux ax ix sx tx vx pair triple val
    obtain_dep ⟨w,wq⟩ := I.total q v
    exact ⟨w,wq,(read w).mpr ⟨(sq w).mpr ⟨q,qx,v,vx,wq⟩,(sat w).mpr
      ⟨q,qx,v,vx,wq,u,ux,a,ax,i,ix,s,sx,t,tx,pair,triple,(ra_sw_val0_iff_l k).mpr val⟩⟩⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (kx : M.mem κ X)
include hw lim kx

theoremₛ Ra_generated_d.number_l {α B b r} (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (ob : M.IsOrdinal b) (lb : Ja_value_d A b B) (xb : M.mem X B)
    (bound : ∀ i, M.mem i r → M.mem i κ ∨ i = κ) (gen : Ra_generated_d k ω A X r p) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo I f X κ := by
  obtain_dep ⟨V,a,L,T,cut,o,order,seed,hull⟩ := gen
  have px := hull.1 p ((seed p).mpr (.inr rfl))
  have tr := ja_value_trans_l K lx
  have tb := ja_value_trans_l K lb
  have cl := ja_value_closed_l K ob lb
  have vb := cl.2 X xb V cut
  have lo := order.mem_l K cl.1 tb vb xb o
  have kb := tb X xb κ kx
  obtain_dep ⟨Q,h,qb,hb,sq,pair⟩ := ja_square_into_l Z hw ob lb lim kb
  have code : Ra_pairing_d k κ Q h := ⟨sq,pair⟩
  obtain_dep ⟨J,jb,fn,call⟩ := ja_sw_operation_l Z ob lb vb xb lo (ra_order_coherence_l K o order).2.1
  have wk := hw.subset_limitOrdinal k lim
  have low := tr κ kx
  obtain_dep ⟨S,read,rud,eval,start⟩ := ra_term_set_l Z hw wk low (ja_value_closed_l K oa lx).1 code tr J p
  have sub : M.MemberSubset S X := fun y ys => ((read y).mp ys).1
  have nat : M.MemberSubset ω S := fun i iw => start (low _ (wk _ iw)) (.inl (wk _ iw))
  apply ja_term_number_l Z ob lb xb kb jb (tb X xb p px) qb hb code fn
  intro x xx
  apply fun xs => ((read x).mp xs).2
  apply hull.2.2 S (fun y yt => start (hull.1 y yt) (((seed y).mp yt).elim
    (fun h => (bound y h).imp_right Or.inl) (fun eq => .inr (.inr eq)))) _ x xx
  refine ⟨sub,?_⟩
  intro u us d n F z form i iw b bw s fs y yx val
  have ds := rd_sformula_mem_l Z hw rud nat form.1
  have ss := rd_finite_seq_mem_l Z hw rud us bw fs
  obtain_dep ⟨q,t,pair,triple⟩ := rd_quad_exists_l k u d i s
  have ts := rud .opair i s i (nat i iw) ss (nat i iw) t (rd_opair_value_l Z.1 pair)
  have qs := rud .triple u d t us ds ts q (rd_triple_value_l Z.1 triple)
  exact eval q qs y yx (call q u d i s t y (sub _ qs) (sub _ us) (sub _ ds) (sub _ (nat i iw))
    (sub _ ss) (sub _ ts) yx pair triple val)

end YesMetaZFC.SetTheory.InnerModel
