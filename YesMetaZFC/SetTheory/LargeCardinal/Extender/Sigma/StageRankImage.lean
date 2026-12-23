import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageFront
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageRanks

/-! # 上界和序数见证的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ γ' f f' P i y a b r A V n z : M.Domain}
variable {h H F p u v w β m E B J L Q s T U W G V' a' ρ τ : M.Domain}
variable {θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (src : Rth_positive_d k ω c X A ρ a p W) (tab : Rth_positive_d k ω b Y E τ a' p' T)
include dst keep img aa pp src tab

/-- 新实参上的真表包含在任意源上界的像中。源中的真表本身可以是外部集合。 -/
theoremₛ Eu_action_d.upper_table_l (cover : M.MemberSubset W V) (vv : Rd_entry_d V V' j) :
    M.MemberSubset T V' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨m,succ,_⟩ := hw.1.2 _ dst.unfold_l.1
  have positive : Rth_table_d k ω b Y β m a' p' T :=
    .inr ⟨n,succ.predecessor_mem,E,τ,succ,dst,tab⟩
  have cy := (uq.level_l Z).2.1
  have ay := act.elementary.inject.1.output_mem_of_pairMember aa
  have inside := positive.bounded_l Z hw cy (cy.naturals_l Z hw ay) (uq.collapse.transitive _ ay)
  intro y yt
  haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ (inside _ yt)
  exact act.entry_in_l Z top dst keep img aa pp tab src cover vv ry yt

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 见证表的像中，每个真条目的标签都严格早于每个多余条目的标签。
仅把有限个名字带回同一个正条件，序数比较留给有界真值。 -/
theoremₛ Eu_action_d.ranks_image_l (cover : M.MemberSubset W V)
    (ranks : Rst_ranks_d k ω X A ρ (Rp_value_d k act.quot.source.model kind h)
      (Rst_ask_d k ω c X a p) V γ f)
    (vv : Rd_entry_d V V' j) (gg : Rd_entry_d γ γ' j) (ff : Rd_entry_d f f' j)
    (yt : M.mem y T) (zv : M.mem z V') (no : ¬ M.mem z T) : Rst_lower_d γ' f' y z := by
  have uq := act.quot
  have hw := uq.source.omega
  have mul := uq.measures
  have yv := act.upper_table_l Z top dst keep img aa pp src tab cover vv _ yt
  have sub := uq.collapse.transitive _ (act.elementary.inject.1.output_mem_of_pairMember vv)
  haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ (sub _ yv)
  haveₛ⟨s,_,sz⟩ := uq.collapse.onto _ (sub _ zv)
  haveₛ⟨u,ug,cu⟩ := act.diagonal gg
  haveₛ⟨v,vf,cv⟩ := act.diagonal ff
  have node {p a} (pa : Rd_entry_d p a J) := (uq.raw.node _).mp (uq.collapse.function.bound_l pa).1
  let ps : Fin 4 → M.Domain := fun i => [u,v,r,s].get i
  let zs : Fin 4 → M.Domain := fun i => [γ',f',y,z].get i
  have vals : ∀ i, Rd_entry_d (ps i) (zs i) J := by rowₛ
  have read := uq.read_l Z vals (set! (γ f y z) ⟪⌜rst_lower_m⌝ₚ(γ,f,y,z)⟫)
    (rst_lower_delta_l ..) (by closedₛ) (Φ := fun a => Rst_lower_d (a 0) (a 1) (a 2) (a 3))
    (fun _ => rst_lower_sat_l Z.1 ..)
  have early := act.before_l Z top dst keep img hx gen aa pp tab ry sz yt no
  have both := ((act.member_l Z vv ry).mp yv).and_l Z mul hw ((act.member_l Z vv sz).mp zv)
  refine read.mpr ((both.and_l Z mul hw early).mono_l fun e fe ok w eval => ?_)
  have cg : γ = w 0 := (node ug).unique_l k fe (cu e fe) (eval 0)
  have cf : f = w 1 := (node vf).unique_l k fe (cv e fe) (eval 1)
  change Rst_lower_d (w 0) (w 1) (w 2) (w 3)
  rw [← cg,← cf]
  exact ranks.earlier _ _ (ok.1.1 _ (eval 2)) (ok.1.2 _ (eval 3)) (ok.2 _ _ (eval 2) (eval 3))

end YesMetaZFC.SetTheory.LargeCardinal
