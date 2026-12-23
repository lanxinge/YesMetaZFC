import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeComposedProgram
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FirstSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax

/-! # 高次代表的低码与支撑
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P i y a b r V n z t h H D : M.Domain}
variable {F q p u v w m u' B J L Q s U G b' σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 一个支撑加上原图参数的低名，就能在正条件上唯一恢复任意代表的每次取值。
组合码在目标低层中构造，不必假设代表函数本身已经在源中。 -/
theoremₛ Eu_action_d.program_name_l (cv : Rd_closed_d V) (vy : M.MemberSubset V Y)
    (wv : M.MemberSubset ω V) (lv : M.MemberSubset L V)
    {Φ : M.Domain → M.Domain → Prop}
    (names : ∀ s, M.mem s X → ∃ u u', M.mem u X ∧ Rd_entry_d u u' j ∧ M.mem u' V ∧
      ∀ z, M.mem z X → (Φ u z ↔ z = s))
    (ry : Rd_entry_d r y J) :
    ∃ w p, M.mem w V ∧ Rd_entry_d p w J ∧
      Ew_big_d ω d L F (fun e => ∀ v z, Ew_value_d d L p e v → M.mem z X →
        (Rg_apply_d act.quot.source.model D σ Φ v z ↔ Ew_value_d d L r e z)) := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  have cx := uq.source.amenable.1
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have node {h z} (hz : Rd_entry_d h z J) := (uq.raw.node h).mp (uq.collapse.function.bound_l hz).1
  haveₛ⟨n,h,f,tag,nw,inj,fp,_⟩ := node ry
  haveₛ⟨a,_,_,_,i,s,code,iw,sX,read⟩ := Rg_set_d.program_l Z hw oa lx uq.source.model
    uq.source.amenable sx ((uq.source.pool _).mp fp)
  haveₛ⟨u,u',ux,uu,uv,one⟩ := names _ sX
  have map := act.bounded_l Z
  have aa := map.fixed_program_l Z hw tr cx sX code.1
  have ii := map.natural_l Z hw tr iw (cx.naturals_l Z hw sX _ iw)
  haveₛ⟨w,pack⟩ := rd_quad_exists_l k u' a i h
  have hv := rd_finite_seq_mem_l Z hw cv (wv _ nw) nw (fn0_function_l k (inj.1.mono_target_l lv))
  have wV := pack.closed_l k cv uv (rd_sformula_mem_l Z hw cv wv code.1) (wv _ iw) hv
  haveₛ⟨p,_,pw⟩ := uq.collapse.onto _ (vy _ wV)
  haveₛ⟨q,qu,cq⟩ := act.diagonal uu
  haveₛ⟨l,la,ca⟩ := act.diagonal aa
  haveₛ⟨b',bi,ci⟩ := act.diagonal ii
  haveₛ⟨o,oh,seed⟩ := act.seeds nw inj
  let ps : Fin 5 → M.Domain := fun j => [p,q,l,b',o].get j
  let val : Fin 5 → M.Domain := fun j => [w,u',a,i,h].get j
  have vals : ∀ j, Rd_entry_d (ps j) (val j) J := by rowₛ
  have point := (uq.read_l Z vals
    (set! (v u a i t) ⟪⌜se_quad_m⌝ₚ(v,u,a,i,t)⟫) (se_quad_delta_l ..) (by closedₛ)
    (Φ := fun v => Se_quad_d (v 0) (v 1) (v 2) (v 3) (v 4))
    (fun _ => se_quad_sat_l Z.1 ..)).mp (se_quad_l.mpr pack)
  refine ⟨w,p,wV,pw,Ew_big_d.mono_l point fun e fe ok v z pv zx => ?_⟩
  haveₛ⟨t,tx,ot,_⟩ := (node oh).value_l k fe
  have qv := cq e fe
  have av := ca e fe
  have iv := ci e fe
  have key : Se_quad_d v u a i t := ok (fun j => [v,u,a,i,t].get j) (by rowₛ)
  have ct := (seed e fe t).mp ot
  have eval := (read _ _ tx zx).trans (Iff.trans
    (show Rd_entry_d t z f ↔ ∃ w, Cp0_d n L d h e w ∧ Rd_entry_d w z f from
      ⟨fun h => ⟨t,ct,h⟩,fun ⟨_,cw,r⟩ => cp0_unique_l Z.1 inj.1 fe cw ct ▸ r⟩)
    (Ew_value_d.read_l tag).symm)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,s',sx',tag',name,run⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp key).unique_l (se_quad_l.mp tag')
    obtain rfl := (one _ sx').mp name
    exact eval.mp run
  intro yes
  exact ⟨u,ux,a,map.inject.1.input_mem_of_pairMember aa,i,map.inject.1.input_mem_of_pairMember ii,
    t,tx,s,sX,key,(one _ sX).mpr rfl,eval.mpr yes⟩

end YesMetaZFC.SetTheory.LargeCardinal
