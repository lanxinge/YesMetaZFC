import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseMinimal

/-! # 从真实坍塌图反读带任意生成界的鼠模型

允许生成界为极限序数。只在图中检验它严格低于坍塌后的临界点，
生成性由第一核给出，可迭代性由目标层回拉。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ ra_same_order_l {V α β X L R}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (a : Ra_order_value_d V α X L)
    (b : Ra_order_value_d V β X R) : L = R := by
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | ab | ba
  · exact (ra_order_value_unique_l K a b).2
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K ob ab a b)).elim
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K oa ba b a)).elim

theoremₛ Dj_result_d.origin_l {ω θ Y V ρ q T L H a s d X U}
    (hw : M.IsOmega ω) (it : Dj_iterable_d k θ Y V) (sub : M.MemberSubset V Y)
    (rt : M.mem ρ θ) (qy : M.mem q Y) (fin : Finite_d I ω q) (ord : ∀ i, M.mem i q → M.IsOrdinal i)
    (oa : M.IsOrdinal a) (order : Ra_order_value_d V a Y L)
    (seed : ∀ x, M.mem x T ↔ M.mem x ρ ∨ x = q) (hull : Ra_sw_hull_d k ω V Y L T H)
    (result : Dj_result_d θ V H s) (code : Rd_triple_d s d X U) (rd : M.mem ρ d) :
    Dj_mouse_code_d k ω s ∧ Dj_origin_d k ω θ Y V ρ q s := by
  have st := it.stage_l Z
  obtain_dep ⟨α, oα, ly⟩ := st.level
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨c, R, model⟩ := spred_exists_l I Z ⟨θ, st.index⟩ sub
  have dst : Dj_stage_model_d I Y V c V R := ⟨⟨fun x hx => ⟨sub x hx, hx⟩, fun _ _ hx => hx⟩, model⟩
  have oρ := st.ordinal.mem rt
  obtain_dep ⟨E, B, A, j, b, core⟩ := ra_c1_exists_l Z hw oα ly model oρ.transitive
    (ty ρ (ty θ st.index ρ rt)) qy
  obtain_dep ⟨T', β, L', ins, oβ, order', old⟩ := core.hull
  obtain rfl := ra_same_order_l Z oa oβ order order'
  obtain rfl := Z.1.eq_of_same_members T T' (fun i => (seed i).trans (ins i).symm)
  obtain rfl := hull.unique_l k old
  obtain ⟨ob, lb, _⟩ := core.level
  obtain_dep ⟨p, e, S, ν, O, J, src, m, pq, add, on', o, gen⟩ := core.generated_l Z hw oα ly model
  obtain_dep ⟨D, stage, dt⟩ := st.pullback_l Z dst ob lb src m
  obtain_dep ⟨g, iso, inv, test⟩ := core.collapse
  obtain_dep ⟨t, tag⟩ := pc_triple_exists_l k D B A
  have new : Dj_result_d θ V H t := ⟨D, B, A, g, tag, ja_value_trans_l K lb, iso.function,
    iso.onto, iso.member, (inv θ D).mp dt, test⟩
  obtain rfl := result.unique_l K new
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code tag
  have sx : Dj_stage_model_d I X U e U S := ⟨⟨fun x hx => ⟨src.2.1 x hx, hx⟩, fun _ _ hx => hx⟩, src⟩
  have iter := it.pullback_l Z stage st sx dst (m.s0_l I) dt
  obtain ⟨fp, op, _⟩ := iso.ordinal_parameter_l Z hw (ja_value_trans_l K lb) ((inv q p).mp pq) fin ord
  have h : Dj_gen1_d k ω d X U ρ p := ⟨rd, fp, op, U, ν, O, J, sx.1, on', o, add, gen⟩
  exact ⟨⟨d, X, U, code, dj_stage0_iff_l.mpr stage, iter, src.2.1, ρ, p, h⟩, d, X, U, p, j,
    code, stage, src.2.1, h, ⟨e, S, c, R, src, model, m⟩, dt, pq, core.fixed⟩

end YesMetaZFC.SetTheory.InnerModel
