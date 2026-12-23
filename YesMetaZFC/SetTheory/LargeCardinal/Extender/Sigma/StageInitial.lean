import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageApproximation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageInitial

/-! # 像表中真实理论的初段性质
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P x y a b δ A V n z h H F p u : M.Domain}
variable {v β E B J L Q T U W G V' W' a' ρ τ θ C' p' K C : M.Domain}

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

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 目标中的真例构成像表的一个初段。逐个把源阶段取像，
无需在目标识别其见证是否最早，也不使用像序的外部良基性。 -/
theoremₛ Eu_action_d.initial_l (ar : M.mem a ρ) (ww : Rd_entry_d W W' j)
    (cc : Rd_entry_d C C' j)
    (before : ∀ x y, M.mem x W → M.mem y W →
      (Rd_entry_d x y C ↔ Rst_lt_d k ω act.quot.source.model A ρ kind h a p x y)) :
    Rst_front_d W' C' T := by
  have uq := act.quot
  have px := act.elementary.inject.1.input_mem_of_pairMember pp
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := top.layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have stage := act.stage_union_l Z top dst keep img aa pp src tab hx gen ar
  refine ⟨act.upper_table_l Z top dst keep img aa pp src tab (fun _ h => h) ww,?_⟩
  intro x xt y yw no
  haveₛ⟨δ,dr,V,V',vv,read,xv⟩ := (stage x).mp xt
  have old : Rst_front_d W C V := by
    have sub : M.MemberSubset V W := fun z zv =>
      (src.ask_l Z uq.source.amenable.1 low px).mpr ((read z).mp zv).sound_l
    exact ⟨sub,fun u uv v vw out => (before _ _ (sub _ uv) vw).mpr
      ⟨δ,dr,(read _).mp uv,fun h => out ((read _).mpr h)⟩⟩
  have new : Rst_front_d W' C' V' := by
    transferₛ from old via (act.bounded_l Z).delta using [ww,cc,vv,rst_front_delta_l] reading rst_front_sat_l
  exact new.2 x xv y yw (fun yv => no ((stage y).mpr ⟨δ,dr,V,V',vv,read,yv⟩))

end YesMetaZFC.SetTheory.LargeCardinal
