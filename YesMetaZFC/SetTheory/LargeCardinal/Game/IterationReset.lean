import YesMetaZFC.SetTheory.LargeCardinal.Game.ResetResult
import YesMetaZFC.SetTheory.LargeCardinal.Game.IterationStep

/-! # 重置工厂的同一次实际落子与下一有限状态

依次读取恒等延伸、活动复制和回答三段见证。逐层消去存在量词，
保留同一工厂给出的树、末行和实际回答，再调用共同的状态保存定理。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Tg_reset_native_d.iteration_l
    {ω c₀ X₀ R₀ o C₀ S₀ γ Bγ A x : M.Domain} {v : Fin 29 → M.Domain} {a : Fin 46 → M.Domain}
    (h : Tg_iteration_d hZF ω c₀ o C₀ S₀ γ Bγ A v a)
    (hN : (smdl_structure_l I (R := v 1) h.model.2.1).Models KP)
    (nc : Nonempty {x : (smdl_structure_l I (R := v 1) h.model.2.1).Domain //
      (smdl_structure_l I (R := v 1) h.model.2.1).mem x ⟨v 5,h.request.context.member⟩})
    (ι : Env (rt_model_l (M := smdl_structure_l I (R := v 1) h.model.2.1)
      ⟨v 5,h.request.context.member⟩ nc) 46) (eq : ∀ i, (ι.bound i).val.val = a i)
    (reset : Tg_reset_native_d hZF ω c₀ X₀ R₀ (v 7) (v 6) (v 8) (v 9) (v 10) (v 11)
      (v 12) (v 20) (v 22) (v 23) (v 0) (v 1) (v 18) (v 19) (v 24) (v 25) (v 26) (v 15)
      o (v 16) C₀ S₀ γ Bγ (v 2) (v 4) (v 5) (v 3) (v 14) h.model hN h.request.context nc ι)
    (letters : M.mem A Bγ) (hx : M.mem x A) :
    ∃ w b, Tg_iteration_d hZF ω c₀ o C₀ S₀ γ Bγ A w b ∧ Tg_iteration_next_d hZF ω c₀ x v w a b := by
  have low : M.PairMember I (v 14) (ι.bound 24).val.val (v 1) :=
    Eq.mpr (congrArg (fun z => M.PairMember I (v 14) z (v 1)) (eq 24)) h.request.below
  obtain_dep ⟨θ,T₁,Q₁,G₁,E₁,j₁,H₁,ST₁,QT₁,GT₁,q₁,_,mid,first,node₁,edge₁,identity,_,_,history₁,rows₁,codes₁,maps₁,_,_,_,_,_,_,ρ,_,request,_,length_empty,short_empty,tag_empty,graph_empty,tree_eq,_,_,L,W,r,_,code,_,X,K,R₁,F,c₁,d₁,Y,S,j₀,κ₁,U₁,D₁,u₁,_,
    V,Γ,k,Ls,Js,Os,Zs,Ds,ps,Vs,Ws,qs,d₂,P,R₂,j₂,q₂,p₂,_,_,_,_,θ₂,T₂,Q₂,G₂,E₂,Λ₂,H₂,ST₂,QT₂,GT₂,u₂,Y₂,β₂,B₂,σ₂,χ₂,φ,Uc,Vc,Dc,t,tree₂,second,critical,qn₂,edge₂,_,_,lf₂,levels₂,_,history₂,rows₂,codes₂,maps₂,last,bound₂,_,
    Aₚ,Qₚ,Bₚ,eₚ,Dₚ,Bp,tₚ,_,_,_,_,_,_,_,_,model,w₂,η₂,C₂,_,_,_,context,nd,ι₂,ε₂,_,_,_,_,_,_,_,z₂,_,_,_,_,_,_,_,_,_,_,_,_,_,Aq,Uq,Dq,rq,mq,bq,hq,qq,_,_,_,_,ready⟩ := reset
  have empty_a : a 23 = a 1 :=
    (eq 23).symm.trans ((request 18).symm.trans (tag_empty.trans (eq 1)))
  have below : M.PairMember I (v 14) (ρ.bound 21).val.val (v 1) :=
    Eq.mpr (congrArg (fun z => M.PairMember I (v 14) z (v 1)) (request 14)) low
  have pad := mid.diagram.elementary (v 7) (v 6) j₁ (v 15) (v 0) (v 1)
    (v 15) (v 0) (v 1) edge₁ (first.2.2.1 _ _ h.node) node₁ h.model h.model
  obtain_dep ⟨y,_,point⟩ := pad.1.1.2.2 (ι.bound 7).val.val (ι.bound 7).val.property
  have fixed : M.PairMember I (ι.bound 7).val.val (ι.bound 7).val.val j₁ :=
    (identity _ _ point).symm ▸ point
  have tree_point : M.PairMember I (a 7) (ρ.bound 19).val.val j₁ :=
    Eq.mp (congrArg (fun y => M.PairMember I y (ρ.bound 19).val.val j₁) (eq 7))
      (Eq.mpr (congrArg (fun y => M.PairMember I (ι.bound 7).val.val y j₁) tree_eq) fixed)
  have parent : Tg_iteration_parent_d hZF v a (v 7) G₁
      ⟨v 6,v 15,v 0,v 1,v 2,v 4,v 5,L.val,W.val,r,q₁,v 18,v 19⟩ :=
    ⟨j₁,edge₁,Or.inl ⟨empty_a,rfl,(fun i => (ρ.bound i).val.val),code,tree_point,
      length_empty.trans (request 1).symm,short_empty.trans (request 1).symm,
      tag_empty.trans (request 1).symm,graph_empty.trans (request 1).symm⟩⟩
  exact h.finish_l hZF mid first tree₂ second lf₂ levels₂ history₂
    (fun z hz => rows₂ z (rows₁ z hz)) (fun z hz => codes₂ z (codes₁ z hz))
    (fun z hz => maps₂ z (maps₁ z hz)) last qn₂ edge₂ bound₂ (critical h.critical) ready.1 (funext eq) parent rfl below letters hx

end YesMetaZFC.SetTheory.LargeCardinal
