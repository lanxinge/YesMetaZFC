import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairResult
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TargetLayer

/-! # 较高次数从前行生成最早缺失对
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i b A V n h H D F w β m E B : M.Domain}
variable {J L Q U W G ξ ρ σ τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 高次商的末行。前一行的投射界来自低级正确性，
本行由逐点像的上确界给出；在 ω 处的完整性恰好允许升阶。 -/
theoremₛ Eu_action_d.high_successor_l (succ : M.SuccessorOf n m)
    (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ)) (hy : Ra_height_d β Y)
    (dst : Rth_level_d k ω b Y β n E τ) (named : Eu_named_d k ω θ D σ act.quot.source.model)
    (img : Ra_image_union_d j ρ τ) (gen : Rp_gen_d ω ρ act.quot.source.model (.step θ m D σ) h) :
    Eu_successor_d k ω d P L J j θ n A ρ β E τ h act.quot.source.model act.quot.target := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨_,_,ob,ly,_,cut⟩ := act.construct_l Z oa lx old
  haveₛ⟨V,ξ,prev,row⟩ := dst.prev_l hw succ
  haveₛ⟨base,above⟩ := act.target_layer_l Z hy (fun _ h => h) prev
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have wx := sub _ ((height _).mp top.layer.wide).1
  have ww := (act.bounded_l Z).omega_l k Z hw wx
  have oy := (hy.nonempty_limit_l Z ob ly (act.elementary.inject.1.output_mem_of_pairMember ww)).1
  haveₛ⟨_,_,law,step⟩ := act.sup_l Z top
  have wt := (img _).mpr ((law _).mp (step ω ω top.layer.wide ww))
  have high : Rth_above_d k ω b Y β ω n := by
    intro i inn W w lev
    rcases (succ _).mp inn with lt | eq
    · exact above i lt W w lev
    obtain rfl := Z.1.eq_of_same_members i m eq
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw oy prev
    exact base.wide
  have layer := dst.layer_l Z hw ob ly hy uq.target (uq.level_l Z).2 cut high wt
  have prior : Rk_prev_d k ω b Y β E (.step β m V ξ) :=
    ⟨⟨hy,base,above,E,row,dst.unfold_l.2.1.2 _ wt⟩,row⟩
  exact act.successor_l Z top hy layer prior (act.high_preserve_l Z succ top hy dst named) img gen
    (fun _ hh => act.high_names_l Z top hy prev named img hh gen)

end YesMetaZFC.SetTheory.LargeCardinal
