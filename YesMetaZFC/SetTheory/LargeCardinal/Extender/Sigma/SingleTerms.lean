import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PointwiseNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FiniteSupport

/-! # 高次商中保留低级单值名字
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P i x y a b r V z h H D F : M.Domain}
variable {q p u v w η m B J L Q s U W G ρ σ τ θ p' K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 逐点单值定义确定商里的唯一值。任意候选的名字和原代表
在共同的正条件上逐点相等，因而坍塌后相等。 -/
theoremₛ Eu_action_d.single_term_l {g : Ru_kind M} {tgt : Ru_kind M}
    (los : Eu_pure_d ω d L F J act.quot.source.model act.quot.target g tgt)
    (img : Eu_image_d ω X Y d L F J j ρ τ) (pp : Rd_entry_d p p' j)
    (ry : Rd_entry_d r y J) (qw : Rd_entry_d q W J)
    (good : Ew_big_d ω d L F fun e =>
      ∀ V x, Ew_value_d d L q e V → Ew_value_d d L r e x →
        Rp_denotes_d k ω ρ act.quot.source.model g p V x) :
    Rp_term_d ω τ act.quot.target tgt p' y := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  have tr := ja_value_trans_l K lx
  have node {a b} (ab : Rd_entry_d a b J) := (uq.raw.node _).mp (uq.collapse.function.bound_l ab).1
  haveₛ⟨fin,sub⟩ := uq.finite_support_l Z img qw (good.mono_l fun e fe ok V qv => by
    haveₛ⟨x,_,rx,_⟩ := (node ry).value_l k fe
    exact ⟨(ok V x qv rx).1,(ok V x qv rx).2.1⟩)
  haveₛ⟨φ,pr,hc,read⟩ := rp_eval_l Z uq.source.model tr
  let Ψ := fun a b v => Rs_sat_d uq.target φ (fun i => [a,b,v].get i)
  have test : Rp_form_d uq.target (l := 3) (fun v => Ψ (v 0) (v 1) (v 2)) := by
    refine ⟨φ,pr,hc,fun η => (rs_sat_iff_l uq.target hc η).symm.trans (iff_of_eq ?_)⟩
    unfold Ψ
    apply congrArg (Rs_sat_d uq.target φ)
    rowₛ
  refine ⟨W,(uq.collapse.function.bound_l qw).2,fin,sub,Ψ,test,fun z zy => ?_⟩
  haveₛ⟨s,_,sz⟩ := uq.collapse.onto _ zy
  haveₛ⟨u,up,constant⟩ := act.diagonal pp
  let ps : Fin 3 → M.Domain := fun i => [s,q,u].get i
  let v : Fin 3 → M.Domain := fun i => [z,W,p'].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have sep := uq.source.separates_l Z uq.measures oa lx old
  have same := (uq.raw.equal_l Z hw uq.measures sep uq.collapse sz ry).trans (ew_cmp_iff_l true)
  have point {e V a x} (fe : Fn0_d L d e) (qv : Ew_value_d d L q e V) (sa : Ew_value_d d L s e a)
      (ok : Rp_denotes_d k ω ρ uq.source.model g p V x) :
      Rp_instance_d uq.source.model g φ a V p ↔ a = x := by
    haveₛ⟨_,ax,_,ea⟩ := (node sz).value_l k fe
    haveₛ⟨_,vx,_,ev⟩ := (node qw).value_l k fe
    have ax : M.mem a X := ea _ sa ▸ ax
    have vx : M.mem V X := ev _ qv ▸ vx
    exact (rp_instance_iff_l (hs := uq.source.model) (Φ := Rp_eval_d k uq.source.model)
      hc read ax vx).trans (ok.2.2 _ ax)
  refine (los φ pr hc vals).trans (Iff.trans ?_ same.symm)
  constructor
  · intro yes
    refine (Ew_big_d.and_l Z uq.measures hw good yes).mono_l fun e fe h a x sa rx => ?_
    haveₛ⟨V,_,qv,_⟩ := (node qw).value_l k fe
    have pu := constant e fe
    exact (point fe qv sa (h.1 V x qv rx)).mp (h.2 (fun i => [a,V,p].get i) (by rowₛ))
  intro yes
  refine (good.and_l Z uq.measures hw yes).mono_l fun e fe h w eval => ?_
  haveₛ⟨x,_,rx,_⟩ := (node ry).value_l k fe
  have hit := (point fe (eval 1) (eval 0) (h.1 _ _ (eval 1) rx)).mpr (h.2 _ _ (eval 0) rx)
  have eq : p = w 2 := (node up).unique_l k fe (constant e fe) (eval 2)
  exact eq ▸ hit

end YesMetaZFC.SetTheory.LargeCardinal
