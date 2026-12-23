import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairImage

/-! # 从原作用读出高一行及最早缺失对
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P i b A V n h H D F β m E B : M.Domain}
variable {J L Q U G ξ ρ σ τ θ h' K l : M.Domain}

/-- 在原行之上明确取出同一后继号的两张表，并给出最早缺失对。
两张表自己的投射另记，取像不要求这两个新投射已经对应。 -/
structure Eu_successor_d (l : M.Models KP) (ω d P L J j θ n A ρ β E τ h : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) : Prop
    extends Eu_next_d l ω c X b Y d j A ρ E τ h where
  pairs : Ew_weak_d d X Y → ∀ h', Rd_entry_d h h' j →
    ∃ m D σ V ξ, M.SuccessorOf m n ∧ Rth_level_d l ω c X θ m D σ ∧
      Rth_level_d l ω b Y β m V ξ ∧ Eu_pairs_d l ω d P L J j θ n A ρ β E τ D σ V h h' hs sy

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

theoremₛ Eu_action_d.successor_l (hy : Ra_height_d β Y)
    (layer : Rg_level_d k ω b Y β n E τ) {g : Ru_kind M} (prior : Rk_prev_d k ω b Y β E g)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ τ)
    (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
    (names : ∀ h', Rd_entry_d h h' j → Rp_gen_d ω τ act.quot.target g h') :
    Eu_successor_d k ω d P L J j θ n A ρ β E τ h act.quot.source.model act.quot.target := by
  have uq := act.quot
  have hw := uq.source.omega
  have next := act.next_l Z top layer.theory keep img gen
  refine ⟨next,fun weak h' hh => ?_⟩
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have ot := (top.height.nonempty_limit_l Z oa lx (act.elementary.inject.1.input_mem_of_pairMember hh)).1
  have oy := (hy.nonempty_limit_l Z ob ly (act.elementary.inject.1.output_mem_of_pairMember hh)).1
  haveₛ⟨m,D,σ,step,lo,row⟩ := top.layer.theory.next_l Z hw ot
  haveₛ⟨i,V,ξ,succ,hi,dst⟩ := layer.theory.next_l Z hw oy
  obtain rfl := Structure.SuccessorOf.eq Z.1 step succ
  exact ⟨m,D,σ,V,ξ,step,lo,hi,act.pair_of_rows_l Z top hy layer prior row dst lo hi keep next weak hh gen (names _ hh)⟩

end YesMetaZFC.SetTheory.LargeCardinal
