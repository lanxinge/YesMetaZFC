import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformChoice

/-! # 成功阶段的精确定义域与部分选值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R g i x a b δ A V n z h H D F u v w α β : M.Domain}
variable {B T U W ξ x' σ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D kind)
    (name : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include Z hw oa lx hs cl ht layer prior name matrix
variable (lb : M.IsLimitOrdinal β) (lu : Ja_value_d C β U)
    (hu : Ra_height_d σ U) (ux : M.MemberSubset U X)
    (dv : M.mem W U) (graph : Ru_graph_d k ω c X kind F) (fn : Fn0_d W X F)
include lb lu hu ux dv graph
include fn

/-- 先在原来的输入域 W 内分离截至 δ 已成功的点，再在这些点上
选取低码并读出理论输入。得到的部分函数与原代表有相同的次数。 -/
theoremₛ Rk_prev_d.scope_l (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (ds : M.mem δ σ) :
    ∃ T g, M.mem T X ∧ M.MemberSubset T W ∧
      (∀ i x, Rd_entry_d i x F → (M.mem i T ↔ Rst_seen_d k ω X D σ Φ Ψ δ x)) ∧
      Fn0_d T X g ∧ Ru_graph_d k ω c X kind g ∧
      ∀ i w, Rd_entry_d i w g → ∀ x, Rd_entry_d i x F → Rg_input_d X D δ w ∧ Ψ w x := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨V,_,H,vx,tv,dom,ev,_,hx,rows⟩ := prior.records_l Z hw oa lx hs cl ht layer name matrix
    lb lu hu ux dv graph fn ((hu _).mp ds).1
  have wx := ux _ dv
  have om := ux _ ((hu _).mp layer.wide).1
  have dx := tr _ vx _ ev
  let good := fun a i => M.mem a V ∧ Rd_entry_d i a H ∧ Rst_fit_d ω V δ a
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (i V H ω δ) ⟪∃ a ∈ V, ⌜rd_entry0_m⌝ₚ(i,a,H) ∧ ⌜rst_fit_m⌝ₚ(ω,V,δ,a)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rst_fit_delta_l ..)) }
  let ξ := envₛ[V,H,ω,δ]
  have sat i : φ.toUnarySchema.denote ξ i ↔ ∃ a, good a i := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,rst_fit_sat_l k]
    rfl
  haveₛ⟨T,tx,read⟩ := ja_separation_l Z oa lx wx φ ξ (by rowₛ)
  have tw : M.MemberSubset T W := fun i h => ((read i).mp h).1
  have def' : Rs_def_d hs (n := 2) (fun v => good (v 0) (v 1)) := by
    refine rs_delta_l Z hs tr ξ (by rowₛ)
      (set! (a i V H ω δ) ⟪a ∈ V ∧ ⌜rd_entry0_m⌝ₚ(i,a,H) ∧ ⌜rst_fit_m⌝ₚ(ω,V,δ,a)⟫)
      (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) (rst_fit_delta_l ..))) (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,rst_fit_sat_l k]
    rfl
  haveₛ⟨Γ,defΓ,one⟩ := Rs_def_d.single_l Z hw oa lx hs cl old (Φ := good) def'
  let ask := fun w i => ∃ a, M.mem a X ∧ Γ a i ∧ Rk_value_d X Φ a w
  let hit := fun w i => ∀ x, Rd_entry_d i x F → Rg_input_d X D δ w ∧ Ψ w x
  have rules := prior.ready.rules_l Z hw oa lx hs cl
  have test : Ru_def_d hs kind (n := 2) (fun v => ask (v 0) (v 1)) := by
    have left := rules.rename (prior.ready.first_l Z hw oa lx hs defΓ)
      (fun i => ([0,2] : List (Fin 3)).get i)
    exact rules.ex (rules.conj left (rules.rename (prior.value_l Z hw oa lx hs cl name) Fin.castSucc))
  have low : M.MemberSubset σ X := fun _ h => ux _ ((hu _).mp h).1
  have pick i (it : M.mem i T) :
      ∃ w, M.mem w X ∧ hit w i ∧ ∀ z, M.mem z X → (ask z i ↔ z = w) := by
    haveₛ⟨b,ok⟩ := (sat i).mp ((read i).mp it).2
    haveₛ⟨a,ax,⟨_,ia,fit⟩,only⟩ := one i (tr _ tx _ it) ⟨b,tr _ vx _ ok.1,ok⟩
    haveₛ⟨x,_,ix⟩ := fn.2.1 i (tw _ it)
    haveₛ⟨w,yes⟩ := ((rows _ _ ix a).mp ia).2
    refine ⟨w,yes.1,?_,fun z zx => ⟨?_,fun h => ⟨a,ax,(only _ ax).mpr rfl,(yes.value_l low zx).mpr h⟩⟩⟩
    · intro x' ix'
      obtain rfl := (fn0_function_l k fn).1.2 _ _ _ ix' ix
      exact fit.input_l Z yes
    rintro ⟨u,uu,found,val⟩
    obtain rfl := (only _ uu).mp found
    exact (yes.value_l low zx).mp val
  haveₛ⟨g,fg,gg,ok⟩ := prior.ready.function_l Z hw oa lx hs cl tx (Φ := hit) (Ψ := ask) test pick
  refine ⟨T,g,tx,tw,?_,fg,gg,ok⟩
  intro i x ix
  rw [read, sat, rst_record_l Z hw tv dom.1 dom.2.1 (tv _ ev) (rows _ _ ix)]
  exact and_iff_right (fn.bound_l ix).1

end YesMetaZFC.SetTheory.InnerModel
