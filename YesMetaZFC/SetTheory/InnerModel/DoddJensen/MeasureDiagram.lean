import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagramSuccessor

/-! # 单测度阶段列的起点与两种延长

起点、超幂后继和良基直极限都产生同一种阶段图，并保持旧列的精确条目。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem dj_diagram_root_l (Z : M.Models ZF) {z D X U : M.Domain}
    (zero : ∀ x, ¬ M.mem x z) (stage : Dj_stage_d D X U) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L Q G K c A R e, M.SuccessorOf β z ∧ Dj_lim_diagram_d I β L Q G K ∧
      Dj_stage_model_d I X U c A R ∧ Rd_entry_d z c Q ∧ Rd_entry_d z D K ∧ It_map_d G z z e ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x X ∧ x = y) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T, order, _, _⟩ := it_linear_order_l k (Structure.IsOrdinal.of_no_members zero)
  have emptyT p (hp : M.mem p T) : False := by
    obtain_dep ⟨i, j, tag⟩ := order.relation p hp
    exact zero i (order.bound i j ⟨p, tag, hp⟩).1
  have no {i a} (hi : Rd_entry_d i a z) : False := hi.elim fun p hp => zero p hp.2
  have noMap {i j f} (hf : It_map_d z i j f) : False := hf.elim fun _ h => no h.2
  have fn : M.IsSetFunction I z := ⟨fun p hp => (zero p hp).elim, fun _ _ _ hf _ => (no hf).elim⟩
  have domain : M.IsDomainOf I z z := fun i => ⟨fun hi => (zero i hi).elim, fun ⟨a, ia⟩ => (no ia).elim⟩
  have old : Dj_lim_diagram_d I z T z z z := ⟨
    ⟨order, fn, domain, fun _ _ ic => (no ic).elim, fn,
      fun p => ⟨fun hp => (emptyT p hp).elim, fun ⟨_, pf⟩ => (no pf).elim⟩,
      fun _ _ _ _ _ _ _ _ _ _ ic _ => (no ic).elim, fun _ _ map => (noMap map).elim,
      fun _ _ _ _ _ _ map => (noMap map).elim⟩,
    fun i _ hi _ => (zero i hi).elim, fn, domain,
    fun _ _ _ _ ic => (no ic).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ ic => (no ic).elim,
    fun _ _ _ _ _ _ ix => (no ix).elim⟩
  obtain_dep ⟨c, A, R, model⟩ := dj_stage_model_exists_l Z stage
  have col : Dj_column_d I z z z z D X c R z model.2.1 :=
    ⟨fn, domain, fun _ _ _ _ _ _ fi => (no fi).elim,
      fun _ _ _ _ _ _ iu => (no iu).elim, fun _ _ _ ix => (no ix).elim⟩
  obtain_dep ⟨β, L, Q, G, K, e, hb, chart, qs, ks, gs, es⟩ := dj_diagram_append_l Z old stage model.1 model.2 col
  exact ⟨β, L, Q, G, K, c, A, R, e, hb, chart, model, (qs z c).mpr (.inr ⟨rfl, rfl⟩),
    (ks z D).mpr (.inr ⟨rfl, rfl⟩), (gs z z e).mpr (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩), es⟩

theorem dj_diagram_successor_l (Z : M.Models ZF) {α L Q G K ξ a X U c A R b Y V e : M.Domain}
    (old : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (hα : M.SuccessorOf α ξ)
    (ia : Rd_entry_d ξ a K) (ic : Rd_entry_d ξ c Q) (src : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (stage : Dj_stage_d a X U) (succ : Dj_succ_d a X U b Y V e) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L' Q' G' K' P d S j, M.SuccessorOf β α ∧ Dj_lim_diagram_d I β L' Q' G' K' ∧
      Dj_stage_d b Y V ∧ Dj_stage_model_d I Y V d V S ∧
      Rd_entry_d ξ e P ∧
      (∀ i c', Rd_entry_d i c' Q' ↔ Rd_entry_d i c' Q ∨ i = α ∧ c' = d) ∧
      (∀ i a', Rd_entry_d i a' K' ↔ Rd_entry_d i a' K ∨ i = α ∧ a' = b) ∧
      (∀ i j' f, It_map_d G' i j' f ↔ It_finish_d α G P j i j' f) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨st, _, _, _⟩ := dj_succ_stage_l Z stage succ
  have s := succ
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, pred, _, _, _⟩ := s
  have sub := fun y hy => ((pred y).mp hy).1
  obtain_dep ⟨d, S, target⟩ := spred_exists_l (kp_pair_l k) Z ⟨b, st.index⟩ sub
  have cut : Ra_cut_d V Y V := ⟨fun y hy => ⟨sub y hy, hy⟩, fun _ _ hy => hy⟩
  obtain_dep ⟨P, col, last⟩ := dj_successor_column_l Z old hα ia ic src stage succ target
  obtain_dep ⟨β, L', Q', G', K', j, hβ, chart, qs, ks, gs, _⟩ := dj_diagram_append_l Z old st cut target col
  exact ⟨β, L', Q', G', K', P, d, S, j, hβ, chart, st, ⟨cut, target⟩, last, qs, ks, gs⟩

theorem dj_diagram_limit_l (Z : M.Models ZF) {α L Q G K b Y V P : M.Domain}
    (old : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (lim : M.IsLimitOrdinal α)
    (succ : Dj_limit_succ_d α L Q G K b Y V P) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L' Q' G' K' d S e, M.SuccessorOf β α ∧ Dj_lim_diagram_d I β L' Q' G' K' ∧
      Dj_stage_d b Y V ∧ Dj_stage_model_d I Y V d V S ∧
      (∀ i c', Rd_entry_d i c' Q' ↔ Rd_entry_d i c' Q ∨ i = α ∧ c' = d) ∧
      (∀ i a', Rd_entry_d i a' K' ↔ Rd_entry_d i a' K ∨ i = α ∧ a' = b) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f) := by
  obtain_dep ⟨d, S, target, stage, col⟩ := dj_limit_column_l Z old lim.2.1 succ
  have cut : Ra_cut_d V Y V := ⟨fun y hy => ⟨target.2.1 y hy, hy⟩, fun _ _ hy => hy⟩
  obtain_dep ⟨β, L', Q', G', K', e, hβ, chart, qs, ks, gs, _⟩ := dj_diagram_append_l Z old stage cut target col
  exact ⟨β, L', Q', G', K', d, S, e, hβ, chart, stage, ⟨cut, target⟩, qs, ks, gs⟩

end YesMetaZFC.SetTheory.InnerModel
