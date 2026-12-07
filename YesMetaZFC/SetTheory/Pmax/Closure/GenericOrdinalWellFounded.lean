import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck
import YesMetaZFC.SetTheory.OrdinalChoice
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 原末商序数部分的内部良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Co_terminal_ord_rep_d / co_terminal_ord_rep_m (P i x b) in M using hE :=
  ⟪Formula.satisfies_isOrdinal_iff(x) ∧ ∃ f, rd_entry0_sat_l(i,f,P) ∧ rd_entry0_sat_l(x,b,f)⟫

variable (hE : Extensional M) in
private set_predicate Co_ordinal_pre_stage_d / co_ordinal_pre_stage_m (P A S a i) in M using hE :=
  ⟪∃ b ∈ A, rd_entry0_sat_l(b,a,S) ∧ ∃ x, Co_terminal_ord_rep_d(P,i,x,b)⟫

variable (hE : Extensional M) in
private set_predicate Co_ordinal_pre_value_d / co_ordinal_pre_value_m (P A S F a x) in M using hE :=
  ⟪∃ i, rd_entry0_sat_l(a,i,F) ∧ ∃ b ∈ A, rd_entry0_sat_l(b,a,S) ∧ Co_terminal_ord_rep_d(P,i,x,b)⟫

variable (hE : Extensional M) in
private set_predicate Co_ordinal_next_d / co_ordinal_next_m (P F U a b) in M using hE :=
  ⟪∃ i x, rd_entry0_sat_l(a,i,F) ∧ rd_entry0_sat_l(a,x,U) ∧ Co_terminal_ord_rep_d(P,i,x,b)⟫

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 对原商序数代表的任意非空子集，若无极小元，则每次选最早代表阶段及最小代表序数。
    两次唯一值替代和 ω 递归给出实际下降图。故无需依赖选择就能证明序数部分良基。 -/
theorem co_terminal_ordinal_wf_l {ω Ω T Q G d Y S P : M.Domain} (hw : M.IsOmega ω)
    (diag : It_diagram_d I ω Ω T Q G) (cone : It_cone_d I ω Ω Q G d Y S P)
    (good : ∀ f, ¬ Il_descent_d ω Y S f) :
    ∃ O, (∀ b, M.mem b O ↔ M.mem b Y ∧ ∃ i x, Co_terminal_ord_rep_d P i x b) ∧ Wf_rel_d O S := by
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (co_terminal_ord_rep_m (.bound 3) (.bound 1) .newest (.bound 2))) }
  have sat b : φ.denote ρ b ↔ ∃ i x, Co_terminal_ord_rep_d P i x b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,co_terminal_ord_rep_sat_l Z.1]
    rfl
  obtain_dep ⟨O,read⟩ := ZF.separation_exists_d Z φ ρ Y
  have spec b := (read b).trans (and_congr_right fun _ => sat b)
  refine ⟨O,spec,?_⟩
  intro A sub ne
  apply Classical.byContradiction
  intro no
  have next a (ha : M.mem a A) : ∃ b, M.mem b A ∧ Rd_entry_d b a S := by
    apply Classical.byContradiction
    intro h
    exact no ⟨a,ha,fun b hb ab => h ⟨b,hb,ab⟩⟩
  have inStage {i f : M.Domain} (h : Rd_entry_d i f P) : M.mem i Ω := (cone.domain i).mpr ⟨f,h⟩
  obtain_dep ⟨V,tc⟩ := ZF.tc_exists_l I Z Q
  obtain_dep ⟨U,sing⟩ := KP.exists_singleton K V
  obtain_dep ⟨θ,ord,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) U
  have xθ {i x b} (r : Co_terminal_ord_rep_d P i x b) : M.mem x θ := by
    obtain_dep ⟨ox,f,if',xb⟩ := r
    obtain_dep ⟨c,X,R,ic,m⟩ := diag.model_l Z (inStage if')
    have em := cone.elementary i f c X R if' ic m
    have cV := (rd_entry_transitive_l tc.1 tc.2.1 ic).2
    have XV := (m.1.mem_l M tc.1 cV).1
    exact bound V ((sing V).mpr rfl) x (tc.1 X XV x (em.1.1.input_mem_of_pairMember xb)) ox
  let σ : Env M 3 := ⟨fun i => [P,A,S].get i,fun _ => A⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ co_ordinal_pre_stage_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have psi a i : ψ.denote σ a i ↔ Co_ordinal_pre_stage_d P A S a i := readₛ co_ordinal_pre_stage_sat_l Z.1 ..
  obtain_dep ⟨F,fn,sel⟩ := ZF.ordinal_uniformize_l Z ψ σ (D := A) diag.order.ordinal
    (fun a ha => by
      obtain_dep ⟨b,hb,ba⟩ := next a ha
      obtain_dep ⟨_,i,x,r⟩ := (spec b).mp (sub b hb)
      exact ⟨i,(psi a i).mpr ⟨b,hb,ba,x,r⟩⟩)
    (fun a i ha h => by
      obtain_dep ⟨_,_,_,_,_,f,if',_⟩ := (psi a i).mp h
      exact inStage if')
  let η : Env M 4 := ⟨fun i => [P,A,S,F].get i,fun _ => F⟩
  let χ : BinarySchema 4 := {
    code := closedₛ co_ordinal_pre_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have chi a x : χ.denote η a x ↔ Co_ordinal_pre_value_d P A S F a x := readₛ co_ordinal_pre_value_sat_l Z.1 ..
  obtain_dep ⟨U',funU,selU⟩ := ZF.ordinal_uniformize_l Z χ η (D := A) ord
    (fun a ha => by
      obtain_dep ⟨i,_,ai⟩ := fn.2.1 a ha
      obtain_dep ⟨b,hb,ba,x,r⟩ := (psi a i).mp (sel a i ai)
      exact ⟨x,(chi a x).mpr ⟨i,ai,b,hb,ba,r⟩⟩)
    (fun a x _ h => by
      obtain_dep ⟨i,_,b,_,_,r⟩ := (chi a x).mp h
      exact xθ r)
  let ξ : Env M 3 := ⟨fun i => [P,F,U'].get i,fun _ => A⟩
  let ζ : BinarySchema 3 := {
    code := closedₛ co_ordinal_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have zeta a b : ζ.denote ξ a b ↔ Co_ordinal_next_d P F U' a b := readₛ co_ordinal_next_sat_l Z.1 ..
  have chosen a (ha : M.mem a A) : ∃ b, M.mem b A ∧ Rd_entry_d b a S ∧ ζ.denote ξ a b := by
    obtain_dep ⟨x,_,ax⟩ := funU.2.1 a ha
    obtain_dep ⟨i,ai,b,hb,ba,r⟩ := (chi a x).mp (selU a x ax)
    exact ⟨b,hb,ba,(zeta a b).mpr ⟨i,x,ai,ax,r⟩⟩
  have equal a b c (ab : ζ.denote ξ a b) (ac : ζ.denote ξ a c) : b = c := by
    obtain_dep ⟨i,x,ai,ax,ox,f,if',xb⟩ := (zeta a b).mp ab
    obtain_dep ⟨j,y,aj,ay,oy,g,jg,yc⟩ := (zeta a c).mp ac
    have ei := (fn0_function_l K fn).1.2 a i j ai aj
    have ex := (fn0_function_l K funU).1.2 a x y ax ay
    subst j y
    have ef := cone.function.2 i f g if' jg
    subst g
    obtain_dep ⟨d₀,D,R,id,m⟩ := diag.model_l Z (inStage if')
    exact (cone.elementary i f d₀ D R if' id m).1.1.1.2 x b c xb yc
  obtain_dep ⟨g,fg,gr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ζ ξ (source := A) (target := A)
    (fun a ha => (chosen a ha).imp fun _ h => h.2.2)
    (fun a _ b c => equal a b c)
    (fun a b ha h => by
      obtain_dep ⟨c,hc,_,r⟩ := chosen a ha
      exact equal a c b r h ▸ hc)
  obtain_dep ⟨a,ha⟩ := ne
  obtain_dep ⟨f,ff,_,step⟩ := ZFC.iterate_l I Z hw fg ha
  have fy : M.IsSetFunctionFromTo I f ω Y := ff.mono_target_l I (fun a ha => ((spec a).mp (sub a ha)).1)
  apply good f
  refine ⟨fn0_of_function_l K fy,fun i iw j jw sj x hx y hy ix jy => ?_⟩
  have xy := (gr x y).mp (step i j x y sj ix jy)
  obtain_dep ⟨c,_,cx,ref⟩ := chosen x xy.1
  exact equal x c y ref xy.2 ▸ cx

end YesMetaZFC.SetTheory.Pmax
