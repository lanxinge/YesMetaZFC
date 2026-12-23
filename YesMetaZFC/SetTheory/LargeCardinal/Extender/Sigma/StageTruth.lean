import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageMatrix
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PureLos

/-! # 统一条目矩阵的逐点判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i y a b r h H F p u v w : M.Domain}
variable {χ B J L Q s U G a' p' K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 只固定理论的界 a 与参数 p，任意条目和低表输入均可逐点变化。 -/
theoremₛ Eu_action_d.ask_l (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j) :
    Eu_relation_d (l := 2) ω d L F J
      (fun v => Rst_ask_d k ω c X a p (v 0) (v 1))
      (fun v => Rst_ask_d k ω b Y a' p' (v 0) (v 1)) := by
  intro ps v vals
  have uq := act.quot
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cl⟩ := uq.level_l Z
  haveₛ⟨r,ra,cr⟩ := act.diagonal aa
  haveₛ⟨s,sp,cs⟩ := act.diagonal pp
  let names : Fin 4 → M.Domain := fun i => [ps 0,ps 1,r,s].get i
  let u : Fin 4 → M.Domain := fun i => [v 0,v 1,a',p'].get i
  have val : ∀ i, Rd_entry_d (names i) (u i) J := by rowₛ [vals 0,vals 1]
  haveₛ⟨φ,pr,hc,read⟩ := rst_ask_formula_l Z uq.source.omega
  have node {r y} (ry : Rd_entry_d r y J) := (uq.raw.node _).mp (uq.collapse.function.bound_l ry).1
  have law : Eu_relation_d (l := 4) ω d L F J
      (fun w => Rst_ask_d k ω c X (w 2) (w 3) (w 0) (w 1))
      (fun w => Rst_ask_d k ω b Y (w 2) (w 3) (w 0) (w 1)) := by
    intro qs w all
    refine uq.rephrase_l Z (Φ := Rs_sat_d uq.source.model φ) (Ψ := Rs_sat_d uq.target φ)
      (χ := fun w => Rst_ask_d k ω c X (w 2) (w 3) (w 0) (w 1))
      (ψ := fun w => Rst_ask_d k ω b Y (w 2) (w 3) (w 0) (w 1))
      (fun {_ _} v => uq.sat_l Z pr hc v) ?_ ?_ all
    · intro w inside
      let η : Env (smdl_structure_l I (R := R) uq.source.model.1.2.1) 4 :=
        ⟨fun i => ⟨w i,inside i⟩,fun _ => ⟨w 0,inside 0⟩⟩
      exact (rs_sat_iff_l uq.source.model hc η).trans (read oa lx uq.source.model uq.source.amenable η)
    intro w inside
    let η : Env (smdl_structure_l I (R := S) uq.target.1.2.1) 4 :=
      ⟨fun i => ⟨w i,inside i⟩,fun _ => ⟨w 0,inside 0⟩⟩
    exact (rs_sat_iff_l uq.target hc η).trans (read ob ly uq.target cl η)
  refine (law val).trans ⟨?_,?_⟩
  · intro yes
    refine Ew_big_d.mono_l yes fun e fe h w eval => ?_
    have ac := cr e fe
    have pc := cs e fe
    exact h (fun i => [w 0,w 1,a,p].get i) (by rowₛ [eval 0,eval 1])
  intro yes
  refine Ew_big_d.mono_l yes fun e fe h w eval => ?_
  have ax : a = w 2 := (node ra).unique_l k fe (cr e fe) (eval 2)
  have px : p = w 3 := (node sp).unique_l k fe (cs e fe) (eval 3)
  change Rst_ask_d k ω c X (w 2) (w 3) (w 0) (w 1)
  rw [← ax,← px]
  exact h (fun i => [w 0,w 1].get i) (by rowₛ [eval 0,eval 1])

end YesMetaZFC.SetTheory.LargeCardinal
