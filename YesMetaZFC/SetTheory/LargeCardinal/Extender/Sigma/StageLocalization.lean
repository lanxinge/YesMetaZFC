import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FiniteSeed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageSupport

/-! # 高一级壳的低支撑表示
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f f' P y a b r A V n z t h H F : M.Domain}
variable {q p u v w β m E B J L Q U G ρ τ ν θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
    (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include dst keep img hx gen

/-- 若高一级单值定义只用对角参数和 r 以下的有限序数集，
则值本身有一个同次数的代表，支撑全在 r 内。无需 r 的各点被对角图固定。 -/
theoremₛ Eu_action_d.local_term_l (rl : M.MemberSubset r L) (pp : Rd_entry_d p p' j)
    (yy : M.mem y Y) (term : Rp_term_d ω r act.quot.target (.step β n E ν) p' y) :
    ∃ q, Rd_entry_d q y J ∧ Eg_word_d ω P d r X q := by
  have uq := act.quot
  haveₛ⟨V,vy,fin,vr,Φ,⟨φ,pr,hc,read⟩,one⟩ := term
  have unique z (zy : M.mem z Y) :
      Rp_instance_d uq.target (.step β n E ν) φ z V p' ↔ z = y :=
    (rp_instance_iff_l hc read zy vy).trans (one _ zy)
  haveₛ⟨m,a,f,o,ar,ov,tag⟩ := act.finite_seed_l Z rl fin vr
  haveₛ⟨v,vY,⟨w,input,key⟩,sat⟩ := (unique y yy).mpr rfl
  haveₛ⟨mat,move⟩ := act.query_l Z pr hc pp
  haveₛ⟨q,z,f',qz,code,t,it,u,uy,pair,yes⟩ := act.local_solution_l Z top dst keep img hx gen
    (Ψ := Eu_query_d uq.source.model φ p) (Ψ' := Eu_query_d uq.target φ p')
    mat move ov tag yy input ⟨v,vY,key,sat⟩
  have zg := uq.collapse.function.bound_l qz
  have eq := (unique _ zg.2).mp ⟨u,uy,⟨t,it,pair⟩,yes⟩
  haveₛ⟨_,_,_,tag',mw,_,fp,fn⟩ := (uq.raw.node _).mp zg.1
  obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag'
  exact ⟨q,eq ▸ qz,m,a,f',code,mw,ar,fp,fn⟩

end YesMetaZFC.SetTheory.LargeCardinal
