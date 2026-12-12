import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderHistoryLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro

/-! # 相对 Jensen 层的有界见证函数

已在层内的良序给每个非空见证纤维选出最小元。实际函数图由一次有界分离
从定义域与见证池的乘积取得。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 每个层内集合的规范良序限制都属于原层。 -/
theorem ja_bounded_order_l (Z : M.Models ZF) {A a X E : M.Domain} (oa : M.IsOrdinal a)
    (hX : Ja_value_d A a X) (hE : M.mem E X) :
    ∃ R, M.mem R X ∧ M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R E := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have cl := ja_value_closed_l K oa hX
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨c, U, hU, S, oc, ⟨p, hp, tag⟩, hEU⟩ := ja_order_cover_l Z oa hX hE
  have hu := ra_order_coherence_l K oc ⟨p, hp, tag⟩
  obtain_dep ⟨T, hTX, tt, hpT, _⟩ := ra_order_history_in_l K cl tx hU oc hp tag
  have sBound : ∃ T, M.mem T X ∧ M.TransitiveSet T ∧ M.mem S T :=
    ⟨T, hTX, tt, (po_pair_bound_l tt hpT tag).2⟩
  have EU := hu.1 E hEU
  let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have sat x y : φ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y S := by
    simp only [schema_eval, φ, rd_entry0_sat_l k.1]; rfl
  obtain_dep ⟨Q, hQ⟩ := rw_rel_exists_l k φ ρ E
  have hq := hQ.congr_l sat
  obtain_dep ⟨Z₀, hZ₀, _, hQZ₀⟩ := rw_rel_enclosed_l k cl.1 tx φ ρ (fun _ => sBound)
    (ja_transitive_enclosure_l Z hX hE) hQ
  refine ⟨Q, tx Z₀ hZ₀ Q hQZ₀, hq.wellorder_l k ?_ ?_ ?_ ?_⟩
  · exact fun x hx => hu.2.1.linear.2.1.1 x (EU x hx)
  · exact fun x hx y hy z hz => hu.2.1.linear.2.1.2 x (EU x hx) y (EU y hy) z (EU z hz)
  · exact fun x hx y hy => (hu.2.1.linear.2.2 x (EU x hx) y (EU y hy)).imp_left (k.1.eq_of_same_members x y)
  · intro D hD nonempty
    obtain_dep ⟨x, hx, hm⟩ := hu.2.1.least D (fun y hy => EU y (hD y hy)) nonempty
    exact ⟨x, hx, fun y hy => (hm y hy).imp_left (k.1.eq_of_same_members x y)⟩

theorem ja_bounded_choice_l (Z : M.Models ZF) {A a X D E R : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d A a X) (hD : M.mem D X) (hE : M.mem E X) (hR : M.mem R X)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R E)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (hρ : ∀ i, M.mem (ρ.bound i) X)
    (total : ∀ i, M.mem i D → ∃ v, M.mem v E ∧ φ.toBinarySchema.denote ρ v i) :
    ∃ f, M.mem f X ∧ Fn0_d D E f ∧
      ∀ i v, Rd_entry_d i v f ↔ M.mem i D ∧ Rw_fiber_min_d (φ.toBinarySchema.denote ρ) E R v i := by
  let k := ZF.modelsKP Z
  have c := (ja_value_closed_l (ZF.models_kpi_l Z) oa hX).1
  obtain_dep ⟨P, hP, hp⟩ := c.exists_l k .prod hD hE hD
  let η := ((ρ.push R).push E).push D
  let ψ : Delta0UnarySchema (n+3) := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (binary_pred_m (rw_fiber_min_s φ).toBinarySchema (fun i => .bound i.succ.succ.succ.succ) .newest (.bound 1))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ((rw_fiber_min_s φ).delta0.bind_l _))) }
  have sat p : ψ.toUnarySchema.denote η p ↔ ∃ i, M.mem i D ∧ ∃ v, M.mem v E ∧
      KPair_d M p i v ∧ Rw_fiber_min_d (φ.toBinarySchema.denote ρ) E R v i := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l k.1, binary_pred_sat_l]
    change (∃ i, M.mem i D ∧ ∃ v, M.mem v E ∧ KPair_d M p i v ∧
      (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push R).push E) v i) ↔ _
    simp only [rw_fiber_min_sat_l k]
  obtain_dep ⟨f, hf, hF⟩ := ja_separation_l Z oa hX hP ψ η (Fin.cases hD (Fin.cases hE (Fin.cases hR hρ)))
  have row p (hp : M.mem p f) := (sat p).mp ((hF p).mp hp).2
  have read i v : Rd_entry_d i v f ↔ M.mem i D ∧ Rw_fiber_min_d (φ.toBinarySchema.denote ρ) E R v i := by
    constructor
    · rintro ⟨p, hpair, hpf⟩
      obtain_dep ⟨j, hj, w, _, hq, hw⟩ := row p hpf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hpair
      exact ⟨hj, hw⟩
    · rintro ⟨hi, hv⟩
      obtain ⟨p, hpair⟩ := (kp_pair_l k).total i v
      exact ⟨p, hpair, (hF p).mpr ⟨(hp p).mpr ⟨i, v, hi, hv.1, hpair⟩,
        (sat p).mpr ⟨i, hi, v, hv.1, hpair, hv⟩⟩⟩
  refine ⟨f, hf, ⟨?_, ?_, ?_⟩, read⟩
  · intro p hp
    obtain_dep ⟨i, hi, v, hv, hpair, _⟩ := row p hp
    exact ⟨i, hi, v, hv, hpair⟩
  · intro i hi
    obtain_dep ⟨v, hv⟩ := rw_fiber_min_exists_l k φ ρ wo (total i hi)
    exact ⟨v, hv.1, (read i v).mpr ⟨hi, hv⟩⟩
  · exact fun i _ v _ w _ hv hw => rw_fiber_min_unique_l k wo ((read i v).mp hv).2 ((read i w).mp hw).2

/-- 有界见证池给出层内统一函数，参数只需属于原层。 -/
theorem ja_uniform_l (Z : M.Models ZF) {A a X D E : M.Domain} (oa : M.IsOrdinal a)
    (hX : Ja_value_d A a X) (hD : M.mem D X) (hE : M.mem E X)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (hρ : ∀ i, M.mem (ρ.bound i) X)
    (total : ∀ i, M.mem i D → ∃ v, M.mem v E ∧ φ.toBinarySchema.denote ρ v i) :
    ∃ f, M.mem f X ∧ Fn0_d D E f ∧ ∀ i v, Rd_entry_d i v f → φ.toBinarySchema.denote ρ v i := by
  obtain_dep ⟨R, hR, wo⟩ := ja_bounded_order_l Z oa hX hE
  obtain_dep ⟨f, hf, fn, read⟩ := ja_bounded_choice_l Z oa hX hD hE hR wo φ ρ hρ total
  exact ⟨f, hf, fn, fun i v h => ((read i v).mp h).2.2.1⟩

end YesMetaZFC.SetTheory.InnerModel
