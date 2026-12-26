import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageBound

/-! # 低支持上截至指定界的全部阶段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a r δ A V n z H D F v α β η B L U : M.Domain}
variable {W ξ σ θ K C Z₀ : M.Domain}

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

/-- 一份层内的表记下从零到 δ 的全部成功记录。
不沿阶段作替代，只在已给定的小矩形上有界分离。 -/
theoremₛ Rk_prev_d.history_l (ds : M.mem δ σ) :
    ∃ L, M.mem L X ∧ ∀ i x, Rd_entry_d i x F → ∀ η, (M.mem η δ ∨ η = δ) →
      (Rd_entry_d η i L ↔ Rst_seen_d k ω X D σ Φ Ψ η x) := by
  haveₛ⟨V,_,H,vx,tv,dom,dv',_,hx,record⟩ := prior.records_l Z hw oa lx hs cl ht layer
    name matrix lb lu hu ux dv graph fn ((hu _).mp ds).1
  have wx := ux _ dv
  have ow := ux _ ((hu _).mp layer.wide).1
  obtainₛ r,succ := ⟪succₛ(δ)⟫
  have rx := rd_succ_closed_l k cl.1 ((ja_value_trans_l K lx) _ vx _ dv') succ
  haveₛ⟨Z₀,zx,prod⟩ := cl.1.exists_l k .prod rx wx rx
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (z r W V H ω) ⟪∃ η ∈ r, ∃ i ∈ W, ⌜kpair0_m⌝ₚ(z,η,i) ∧
      ∃ a ∈ V, ⌜rd_entry0_m⌝ₚ(i,a,H) ∧ ⌜rst_fit_m⌝ₚ(ω,V,η,a)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rst_fit_delta_l ..))))) }
  let ξ := envₛ[r,W,V,H,ω]
  have sat z : φ.toUnarySchema.denote ξ z ↔
      ∃ η, M.mem η r ∧ ∃ i, M.mem i W ∧ KPair_d M z η i ∧
        ∃ a, M.mem a V ∧ Rd_entry_d i a H ∧ Rst_fit_d ω V η a := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,rst_fit_sat_l k]
    rfl
  haveₛ⟨L,le,read⟩ := ja_separation_l Z oa lx zx φ ξ (by rowₛ)
  refine ⟨L,le,fun i x ix η bound => ?_⟩
  have er := (succ η).mpr (bound.elim Or.inl fun eq => .inr (eq ▸ fun _ => Iff.rfl))
  have ev := bound.elim (tv _ dv' η) (fun eq => eq.symm ▸ dv')
  have iw := (fn.bound_l ix).1
  rw [rst_record_l Z hw tv dom.1 dom.2.1 (tv _ ev) (record i x ix)]
  constructor
  · rintro ⟨z,key,zl⟩
    haveₛ⟨_,_,_,_,tag,ok⟩ := (sat z).mp ((read z).mp zl).2
    obtain ⟨rfl,rfl⟩ := I.injective key tag
    exact ok
  intro ok
  haveₛ⟨z,key⟩ := I.total η i
  exact ⟨z,key,(read z).mpr ⟨(prod z).mpr ⟨η,i,er,iw,key⟩,(sat z).mpr ⟨η,er,i,iw,key,ok⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
