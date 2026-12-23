import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageRankCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageBoundedTheory

/-! # 目标理论为阶段像之并
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P x y a b r δ A V n h H F p β : M.Domain}
variable {m E B J L Q T U W G V' a' ρ τ θ p' K : M.Domain}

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

/-- 给定低界的目标理论是各源阶段的像之并。既允许新实参，
也没有要求源的整张高一级理论本身属于源层。 -/
theoremₛ Eu_action_d.stage_union_l (ar : M.mem a ρ) (y : M.Domain) :
    M.mem y T ↔ ∃ δ, M.mem δ ρ ∧ ∃ V V', Rd_entry_d V V' j ∧
      (∀ x, M.mem x V ↔ Rst_true_d k ω act.quot.source.model A ρ kind h a p δ x) ∧ M.mem y V' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have fn := act.elementary.inject.1
  constructor
  · intro yt
    haveₛ⟨m,succ,_⟩ := hw.1.2 _ dst.unfold_l.1
    have positive : Rth_table_d k ω b Y β m a' p' T :=
      .inr ⟨n,succ.predecessor_mem,E,τ,succ,dst,tab⟩
    have cy := (uq.level_l Z).2.1
    have ay := fn.output_mem_of_pairMember aa
    have inside := positive.bounded_l Z hw cy (cy.naturals_l Z hw ay) (uq.collapse.transitive _ ay)
    haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ (inside _ yt)
    haveₛ⟨δ,dr,good⟩ := (act.stage_entry_l Z top dst keep img hx gen aa pp tab ry).mp yt
    haveₛ⟨V,_,_,vx,_,_,_,view,_⟩ := src.stages_l Z hw oa lx uq.source.model uq.source.amenable
      top.height top.layer top.prior hx (fn.input_mem_of_pairMember pp) ar dr
    haveₛ⟨V',_,vv⟩ := fn.2.2 _ vx
    exact ⟨δ,dr,V,V',vv,view,(act.member_l Z vv ry).mpr
      (good.mono_l fun _ _ ok x rx => (view x).mpr (ok _ rx))⟩
  rintro ⟨δ,dr,V,V',vv,view,yv⟩
  haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ (uq.collapse.transitive _ (fn.output_mem_of_pairMember vv) _ yv)
  exact (act.stage_entry_l Z top dst keep img hx gen aa pp tab ry).mpr
    ⟨δ,dr,((act.member_l Z vv ry).mp yv).mono_l fun _ _ ok x rx => (view _).mp (ok _ rx)⟩

/-- 若所有源真例在一个阶段已经成功，整表准确取像。
因此像表出现一个多余条目，就迫使首次成功阶段在投射内无界。 -/
theoremₛ Eu_action_d.bounded_next_l (ar : M.mem a ρ) (dr : M.mem δ ρ)
    (all : ∀ x, M.mem x W → Rst_true_d k ω act.quot.source.model A ρ kind h a p δ x) :
    Rd_entry_d W T j := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have fn := act.elementary.inject.1
  haveₛ⟨V,_,_,vx,_,_,sub,view,_⟩ := src.stages_l Z uq.source.omega oa lx uq.source.model
    uq.source.amenable top.height top.layer top.prior hx (fn.input_mem_of_pairMember pp) ar dr
  obtain rfl := Z.1.eq_of_same_members V W fun x => ⟨sub _,fun xw => (view x).mpr (all _ xw)⟩
  haveₛ⟨V',_,vv⟩ := fn.2.2 _ vx
  have cover := act.upper_table_l Z top dst keep img aa pp src tab (fun _ h => h) vv
  have eq := Z.1.eq_of_same_members T V' fun y => ⟨cover y,fun yv =>
    (act.stage_union_l Z top dst keep img aa pp src tab hx gen ar y).mpr ⟨δ,dr,V,V',vv,view,yv⟩⟩
  exact eq.symm ▸ vv

end YesMetaZFC.SetTheory.LargeCardinal
