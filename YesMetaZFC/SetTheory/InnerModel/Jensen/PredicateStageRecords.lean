import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageGrid

/-! # 把整族候选码的正确性记成一张关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f P i x a δ A V n z h H D F p v w α β : M.Domain}
variable {E B J T U W G N ξ σ κ θ K O C : M.Domain}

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

/-- 在源中同时记录每个输入下全部通过检验的候选码。
域 V 包含 δ，因此足以核验不晚于 δ 的每个阶段。 -/
theoremₛ Rk_prev_d.records_l (ds : M.mem δ σ) :
    ∃ V κ H, M.mem V X ∧ M.TransitiveSet V ∧ Rk_domain_d ω V κ ∧ M.mem δ V ∧ M.mem κ σ ∧
      M.mem H X ∧ ∀ i x, Rd_entry_d i x F → ∀ a,
        Rd_entry_d i a H ↔ M.mem a V ∧ ∃ w, Rk_success_d X D σ Φ Ψ x a w := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨V,_,κ,f,vu,_,ks,fu,dv',⟨_,ob,ord⟩,dom,inj⟩ :=
    rk_domain_l Z hw lb.1 lu lb lu hu (fun _ h => h) ((hu _).mp ds).1
  have vx := ux _ vu
  have wx := ux _ dv
  have tv := (ra_order_coherence_l K ob ord).1
  have ot := (ht.nonempty_limit_l Z oa lx vx).1
  haveₛ⟨G,N,E,T,gx,fg,nx,ex,tx,rows⟩ := prior.grid_l Z hw oa lx hs cl ht layer name matrix
    lb lu hu ux dv graph fn vu (ux _ fu) ks inj
  haveₛ⟨J,jx,ran⟩ := cl.1.exists_l k .range gx gx gx
  haveₛ⟨P,px,prod⟩ := cl.1.exists_l k .prod wx vx wx
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ set! (z W V J G N E T) ⟪∃ i ∈ W, ∃ a ∈ V, ⌜kpair0_m⌝ₚ(z,i,a) ∧
      ∃ O ∈ J, ⌜rd_entry0_m⌝ₚ(i,O,G) ∧ ⌜rk_pass_m⌝ₚ(O,N,E,T,V,a)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rk_pass_delta_l ..))))) }
  let ξ := envₛ[W,V,J,G,N,E,T]
  have sat z : φ.toUnarySchema.denote ξ z ↔
      ∃ i, M.mem i W ∧ ∃ a, M.mem a V ∧ KPair_d M z i a ∧
        ∃ O, M.mem O J ∧ Rd_entry_d i O G ∧ Rk_pass_d O N E T V a := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,rk_pass_sat_l Z.1]
    rfl
  haveₛ⟨H,hx,read⟩ := ja_separation_l Z oa lx px φ ξ (by rowₛ)
  refine ⟨V,κ,H,vx,tv,dom,dv',ks,hx,fun i x ix a => ?_⟩
  haveₛ⟨iw,xx⟩ := fn.bound_l ix
  haveₛ⟨O,_,io⟩ := (fn0_function_l k fg).2.2 _ iw
  haveₛ⟨p,pair,data⟩ := rows i x O ix io
  have pass := data.pass_l Z hw ot layer.theory prior tv dom.1 dom.2.1 vx tr xx pair dom.2.2 (a := a)
  constructor
  · rintro ⟨z,key,zh⟩
    haveₛ⟨_,_,_,av,tag,_,_,iv,ok⟩ := (sat z).mp ((read z).mp zh).2
    obtain ⟨rfl,rfl⟩ := I.injective key tag
    obtain rfl := (fn0_function_l k fg).1.2 _ _ _ io iv
    exact ⟨av,(pass av).mp ok⟩
  rintro ⟨av,yes⟩
  haveₛ⟨z,key⟩ := I.total i a
  exact ⟨z,key,(read z).mpr ⟨(prod _).mpr ⟨i,a,iw,av,key⟩,
    (sat _).mpr ⟨i,iw,a,av,key,O,(ran _).mpr ⟨i,io⟩,io,(pass av).mpr yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
