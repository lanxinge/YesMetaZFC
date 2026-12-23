import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageOutputs
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageBackward
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.RelationOperations

/-! # 高一级关系在原支撑上的解
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f f' P i x y a b r δ A n z t h : M.Domain}
variable {H F q p u v w β m E B J L Q s U G ρ τ ν θ K z' : M.Domain}
variable {l : M.Domain}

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

/-- 商中高一级关系有解时，已有一份解能在实参的原支撑上表示。
所需的共同界从任意一份整表见证取得，随后只在原来的有限幂上选值。 -/
theoremₛ Eu_action_d.local_solution_l {Ψ Ψ' : M.Domain → M.Domain → M.Domain → Prop}
    (mat : Rs_def_d act.quot.source.model (n := 3) (fun v => Ψ (v 0) (v 1) (v 2)))
    (move : Eu_relation_d (l := 3) ω d L F J
      (fun v => Ψ (v 0) (v 1) (v 2)) (fun v => Ψ' (v 0) (v 1) (v 2)))
    (ry : Rd_entry_d r y J) (tag : Rd_triple_d r m a f)
    (uy : M.mem u Y) (input : Rg_input_d Y E ν t) (yes : Ψ' u t y) :
    ∃ q z f', Rd_entry_d q z J ∧ Rd_triple_d q m a f' ∧ ∃ v, Rg_input_d Y E ν v ∧ Ψ' z v y := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have name := rp_value_l Z uq.source.model (ja_value_trans_l K lx) kind hx
  have lift : Eu_relation_d (l := 2) ω d L F J
      (fun v => ∃ z, M.mem z X ∧ Ψ z (v 0) (v 1)) (fun v => ∃ z, M.mem z Y ∧ Ψ' z (v 0) (v 1)) :=
    move.exists_l Z uq (l := 2) mat
  haveₛ⟨δ,dr,early⟩ := act.stage_down_l Z top (Ψ := fun w x => ∃ z, M.mem z X ∧ Ψ z w x)
    (Ψ' := fun w x => ∃ z, M.mem z Y ∧ Ψ' z w x) lift dst keep img hx gen ry input ⟨u,uy,yes⟩
  haveₛ⟨s,v,q,z,_,f',sv,qz,_,code,hit⟩ := act.stage_outputs_l Z top name mat dr ry tag early
  have node {p x} (px : Rd_entry_d p x J) := (uq.raw.node _).mp (uq.collapse.function.bound_l px).1
  have low := (act.sup_input_l Z top keep img dst sv).mpr ⟨δ,dr,
    hit.mono_l fun _ fe ok w sw => by
      haveₛ⟨x,_,rx,_⟩ := (node ry).value_l k fe
      haveₛ⟨z',_,qv,_⟩ := (node qz).value_l k fe
      exact (ok _ _ _ rx sw qv).1⟩
  let ps : Fin 3 → M.Domain := fun i => [q,s,r].get i
  let ys : Fin 3 → M.Domain := fun i => [z,v,y].get i
  have vals : ∀ i, Rd_entry_d (ps i) (ys i) J := by rowₛ
  exact ⟨q,z,f',qz,code,v,low,(move vals).mpr
    (hit.mono_l fun _ _ ok _ ev => (ok _ _ _ (ev 2) (ev 1) (ev 0)).2)⟩

end YesMetaZFC.SetTheory.LargeCardinal
