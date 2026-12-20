import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNextImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestCollapse

/-! # 闭壳的逆坍塌保持相应等级的全部项

每个最小成功者由壳中一次带标号的调用取得。由此在模型内部沿等级归纳，
同时搬运原始操作和统一求值，避免只证明外部标准等级的保持性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ Ra_tclosed_d.winner_l {p y} (wo : M.IsSetCodedWellOrder I P Y)
    (jump : Ra_jump_d k Y P T F) (h : Ra_tclosed_d Y F U)
    (pu : M.mem p U) (yy : M.mem y Y) (win : Ra_win_d Y P T p y) : M.mem y U := by
  obtain_dep ⟨q,qu,z,zu,nz,t⟩ := h.2.1.tag_l k 1 pu
  obtain_dep ⟨o,_,qo⟩ := jump.1.2.2 q (h.1 q qu)
  have tag : Ra_tag_d 1 Y q p := ⟨z,h.1 z zu,nz,t⟩
  have ans := jump.choose_l (h.1 p pu) tag qo
  have single := ans.success_l (fun _ _ xx yx => Ra_win_d.unique_l k wo xx yx) yy win
  have ou := h.2.2 q qu o qo
  exact h.2.1 .union o o o ou ou ou y (ra_unwrap_l single)

theoremₛ Spred_s1map_d.grade_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1) (bij : M.IsSetBijectionFromTo I j X U)
    (g : Ra_grade_d k ω A X L n G H) (s : Ra_grade_d k ω B Y P n F T)
    (closed : Ra_tclosed_d Y F U) : Ra_comm_d j G F ∧ Ra_comm_d j H T := by
  have t := ja_base_l K ob hy sy.1.2.1
  have tx := ja_value_trans_l K hx
  have cx := (ja_value_closed_l K oa hx).1
  have m := f.s0_l I
  have wx := (ra_order_coherence_l K og hl).2.1
  have wy := (ra_order_coherence_l K od hp).2.1
  have finish {n G H F T} (a : Ra_grade_d k ω A X L n G H) (b : Ra_grade_d k ω B Y P n F T)
      (comm : Ra_comm_d j G F) : Ra_comm_d j G F ∧ Ra_comm_d j H T :=
    ⟨comm,m.tm_graph_l Z sx sy tx t.trans t.closed b.functions_l.1 comm a.unfold_l.2.1 b.unfold_l.2.1⟩
  apply hw.induction (fun i => ∀ a b r v, Ra_grade_d k ω A X L i a b → Ra_grade_d k ω B Y P i r v →
    Ra_tclosed_d Y r U → Ra_comm_d j a r ∧ Ra_comm_d j b v) ?_ ?_ ?_
    n g.unfold_l.1 G H F T g s closed
  · obtainₛ D,read := ⟪i ∈ ω | ∀ a b r v, Ra_grade_d(ω,A,X,L,i,a,b) → Ra_grade_d(ω,B,Y,P,i,r,v) →
      Ra_tclosed_d(Y,r,U) → Ra_comm_d(j,a,r) ∧ Ra_comm_d(j,b,v)⟫
    exact ⟨D,read⟩
  · intro e empty a b r v left right _
    exact finish left right (f.sw_flag_l Z oa hx ob hy og hl od hp sx sy
      (left.zero_l empty) (right.zero_l empty))
  intro i _ ih l il a b r v left right cl
  obtain_dep ⟨a',b',h₁,j₁⟩ := left.prev_l hw il
  obtain_dep ⟨r',v',h₂,j₂⟩ := right.prev_l hw il
  have low := cl.prev_l Z t h₂.functions_l.1 h₂.unfold_l.2.1 j₂
  have ev := (ih a' b' r' v' h₁ h₂ low).2
  apply finish left right
  apply m.jump_l Z sx sy tx t.trans cx h₁.functions_l.2 h₂.functions_l.2 ev
    (fun _ _ _ _ xu yv => m.order_l Z oa hx ob hy og hl od hp sx sy xu yv) _ wx wy j₁ j₂
  intro p q y pq yy win
  have qu := bij.1.1.output_mem_of_pairMember pq
  obtain_dep ⟨x,_,xy⟩ := bij.2 y (cl.winner_l Z wy j₂ qu yy win)
  exact ⟨x,xy⟩

end YesMetaZFC.SetTheory.InnerModel
