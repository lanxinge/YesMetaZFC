import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderCoherence
import YesMetaZFC.SetTheory.InnerModel.Order.HistoryLocal

/-! # 相对 Jensen 宏层的有序微层识别

取载体已在原层中的全部微层。它们的索引形成序数截口；覆盖及闭包的
最小性把这个截口处的微层识别为原宏层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_order_rep_d / ra_order_rep_m (A C) in M using k, k.1 :=
  ⟪∃ b R, KP.ord0_sat_l(b) ∧ ra_order_value_sat_l(A, b, C, R)⟫

variable (k : M.Models KP) in
set_predicate Ra_order_access_d / ra_order_access_m (A C x) in M using k, k.1 :=
  ⟪∃ b, ∃ V ∈ C, ∃ R, KP.ord0_sat_l(b) ∧ ra_order_value_sat_l(A, b, V, R) ∧ x ∈ V⟫

variable (k : M.Models KP) in
private set_predicate Ra_order_index_d / ra_order_index_m (A U b) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(b) ∧ ∃ R, ra_order_value_sat_l(A, b, U, R)⟫

variable (k : M.Models KP) in
private set_predicate Ra_order_induct_d / ra_order_induct_m (A b) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(b) → ∀ C, ja_value_sat_l(A, b, C) → ra_order_rep_sat_l(A, C)⟫

private theorem ra_order_next_l (K : M.Models KPi) {A C b U R : M.Domain}
    (c : Ra_closed_d A C) (ob : M.IsOrdinal b) (h : Ra_order_value_d A b U R) (hU : M.mem U C) :
    ∃ d V S, M.IsOrdinal d ∧ M.mem b d ∧ Ra_order_value_d A d V S ∧ M.mem V C ∧ Ra_micro_d A U V := by
  let k := (KPi.models_iff_l.mp K).1
  have p := ra_order_coherence_l K ob h
  obtain_dep ⟨d, od, hs⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨V, S, hV⟩ := ra_order_value_exists_l K A d
  have step := (ra_order_step_correct_l k p.2.1 (ra_order_successor_l K ob hs h hV)).1
  exact ⟨d, V, S, od, hs.predecessor_mem, hV, ra_micro_closed_l k c hU p.1 step, step⟩

private theorem ra_order_cut_l (Z : M.Models ZF) {A C : M.Domain}
    (c : Ra_closed_d A C) (tc : M.TransitiveSet C)
    (cover : ∀ x, M.mem x C → Ra_order_access_d A C x) : Ra_order_rep_d A C := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let ψ : UnarySchema 1 := { code := closedₛ ra_order_rep_m (.bound 1) .newest }
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z ψ ρ C
  have ψsat U : ψ.denote ρ U ↔ Ra_order_rep_d A U := by
    simp only [schema_eval, ψ, ra_order_rep_sat_l k]
    rfl
  have hD U : M.mem U D ↔ M.mem U C ∧ Ra_order_rep_d A U :=
    (hd U).trans (and_congr_right fun _ => ψsat U)
  let φ : BinarySchema 1 := { code := closedₛ ra_order_index_m (.bound 2) (.bound 1) .newest }
  have sat U b : φ.denote ρ U b ↔ M.IsOrdinal b ∧ ∃ R, Ra_order_value_d A b U R := by
    simp only [schema_eval, φ, ra_order_index_sat_l k]
    rfl
  have unique U b d (hb : φ.denote ρ U b) (hd : φ.denote ρ U d) : b = d := by
    obtain_dep ⟨ob, R, h⟩ := (sat U b).mp hb
    obtain_dep ⟨od, S, g⟩ := (sat U d).mp hd
    rcases KP.ordinal_trichotomy_l k ob od with e | hbd | hdb
    · exact e
    · exact (KP.mem_irrefl_d k U (ra_order_mem_l K od hbd h g)).elim
    · exact (KP.mem_irrefl_d k U (ra_order_mem_l K ob hdb g h)).elim
  obtain_dep ⟨L, hl⟩ := ZF.exists_functionalImageOn Z φ ρ D
    (fun U h => by obtain_dep ⟨b, R, ob, hr⟩ := ((hD U).mp h).2; exact ⟨b, (sat U b).mpr ⟨ob, R, hr⟩⟩)
    (fun U _ b d => unique U b d)
  have ix b : M.mem b L ↔ M.IsOrdinal b ∧ ∃ U R, M.mem U C ∧ Ra_order_value_d A b U R := by
    rw [hl b]
    constructor
    · rintro ⟨U, hU, hb⟩
      obtain_dep ⟨ob, R, h⟩ := (sat U b).mp hb
      exact ⟨ob, U, R, ((hD U).mp hU).1, h⟩
    · rintro ⟨ob, U, R, hU, h⟩
      exact ⟨U, (hD U).mpr ⟨hU, b, R, ob, h⟩, (sat U b).mpr ⟨ob, R, h⟩⟩
  have tL : M.TransitiveSet L := by
    intro b hb a hab
    obtain_dep ⟨ob, V, S, hV, hv⟩ := (ix b).mp hb
    obtain_dep ⟨U, R, hu⟩ := ra_order_value_exists_l K A a
    exact (ix a).mpr ⟨ob.mem hab, U, R, tc V hV U (ra_order_mem_l K ob hab hu hv), hu⟩
  have oL := KP.ordinal_of_transitive_l k tL (fun b hb => ((ix b).mp hb).1)
  obtain_dep ⟨W, T, hW⟩ := ra_order_value_exists_l K A L
  have ext b (hb : M.mem b L) : ∃ d, M.mem d L ∧ M.mem b d := by
    obtain_dep ⟨ob, U, R, hU, h⟩ := (ix b).mp hb
    obtain_dep ⟨d, V, S, od, hbd, hV, hVC, _⟩ := ra_order_next_l K c ob h hU
    exact ⟨d, (ix d).mpr ⟨od, V, S, hVC, hV⟩, hbd⟩
  have e : C = W := by
    classical
    apply Z.1.eq_of_same_members
    intro x
    by_cases ne : ∃ b, M.mem b L
    · rw [ra_order_limit_l K ⟨oL, ne, ext⟩ hW x]
      constructor
      · intro hx
        obtain_dep ⟨b, U, hU, R, ob, h, hxU⟩ := cover x hx
        exact ⟨b, (ix b).mpr ⟨ob, U, R, hU, h⟩, U, R, h, hxU⟩
      · rintro ⟨b, hb, U, R, h, hxU⟩
        obtain_dep ⟨_, V, S, hV, hv⟩ := (ix b).mp hb
        exact tc V hV x ((ra_order_value_unique_l K h hv).1 ▸ hxU)
    · refine iff_of_false (fun hx => ?_) ((ra_order_zero_l K (fun b hb => ne ⟨b, hb⟩) hW).1 x)
      obtain_dep ⟨b, U, hU, R, ob, h, _⟩ := cover x hx
      exact ne ⟨b, (ix b).mpr ⟨ob, U, R, hU, h⟩⟩
  exact ⟨L, T, oL, e.symm ▸ hW⟩

private theorem ra_order_macro_step_l (Z : M.Models ZF) {A U C : M.Domain}
    (seed : Ra_order_rep_d A U) (h : Ja_step_d A U C) : Ra_order_rep_d A C := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  obtain_dep ⟨b, R, ob, hU⟩ := seed
  obtain_dep ⟨c, _, hUC⟩ := ja_step_spec_l K h
  have tc := ja_step_trans_l K (ra_order_coherence_l K ob hU).1 h
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => A), fun _ => A⟩
  let φ : UnarySchema 2 := { code := closedₛ ra_order_access_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ ρ C
  have sat x : φ.denote ρ x ↔ Ra_order_access_d A C x := by
    simp only [schema_eval, φ, ra_order_access_sat_l k]
    rfl
  have dm x : M.mem x D ↔ M.mem x C ∧ Ra_order_access_d A C x :=
    (hd x).trans (and_congr_right fun _ => sat x)
  have stages (L : List M.Domain) (hL : ∀ x ∈ L, Ra_order_access_d A C x) :
      ∃ d V S, M.IsOrdinal d ∧ Ra_order_value_d A d V S ∧ M.mem V C ∧ ∀ x ∈ L, M.mem x V := by
    induction L with
    | nil => exact ⟨b, U, R, ob, hU, hUC, fun _ hx => (List.not_mem_nil hx).elim⟩
    | cons x L ih =>
      obtain_dep ⟨d, V, S, od, hV, hVC, inside⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      obtain_dep ⟨e, W, hWC, T, oe, hW, hx⟩ := hL x (List.mem_cons_self ..)
      rcases KP.ordinal_trichotomy_l k od oe with same | hde | hed
      · subst e
        have e := (ra_order_value_unique_l K hV hW).1
        exact ⟨d, V, S, od, hV, hVC, fun y hy =>
          (List.mem_cons.mp hy).elim (fun r => r ▸ (e.symm ▸ hx)) (inside y)⟩
      · have inc := (ra_order_end_l K oe hde hV hW).1
        exact ⟨e, W, T, oe, hW, hWC, fun y hy =>
          (List.mem_cons.mp hy).elim (fun r => r ▸ hx) (fun hy => inc y (inside y hy))⟩
      · have inc := (ra_order_end_l K od hed hW hV).1
        exact ⟨d, V, S, od, hV, hVC, fun y hy =>
          (List.mem_cons.mp hy).elim (fun r => r ▸ inc x hx) (inside y)⟩
  have dc : Ra_closed_d A D := by
    constructor
    · intro f x y z hx hy hz v hval
      obtain_dep ⟨d, V, S, od, hV, hVC, hL⟩ := stages [x, y, z] (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with e | e | e
        · exact e.symm ▸ ((dm x).mp hx).2
        · exact e.symm ▸ ((dm y).mp hy).2
        · exact e.symm ▸ ((dm z).mp hz).2)
      obtain_dep ⟨e, W, T, oe, _, hW, hWC, step⟩ := ra_order_next_l K c od hV hVC
      obtain_dep ⟨B, hB, hw⟩ := (ra_micro_iff_l k).mp step
      have inp w hw := (hB w).mpr (Or.inl (hL w hw))
      have hv := (hw v).mpr (Or.inr (Or.inl ⟨f, x, y, z, inp x (by simp), inp y (by simp), inp z (by simp), hval⟩))
      exact (dm v).mpr ⟨tc W hWC v hv, e, W, hWC, T, oe, hW, hv⟩
    · intro x hx v hcut
      obtain_dep ⟨d, V, hVC, S, od, hV, hxV⟩ := ((dm x).mp hx).2
      obtain_dep ⟨e, W, T, oe, _, hW, hWC, step⟩ := ra_order_next_l K c od hV hVC
      obtain_dep ⟨B, hB, hw⟩ := (ra_micro_iff_l k).mp step
      have hv := (hw v).mpr (Or.inr (Or.inr ⟨x, (hB x).mpr (Or.inl hxV), hcut⟩))
      exact (dm v).mpr ⟨tc W hWC v hv, e, W, hWC, T, oe, hW, hv⟩
  obtain_dep ⟨d, V, S, od, _, hV, hVC, step⟩ := ra_order_next_l K c ob hU hUC
  obtain_dep ⟨B, hB, hv⟩ := (ra_micro_iff_l k).mp step
  obtain_dep ⟨B', hB', close⟩ := h
  have e := Structure.SuccessorOf.eq k.1 hB' hB
  subst B'
  have subD : M.MemberSubset B D := by
    intro x hx
    have hxV := (hv x).mpr (Or.inl hx)
    exact (dm x).mpr ⟨tc V hVC x hxV, d, V, hVC, S, od, hV, hxV⟩
  exact ra_order_cut_l Z c tc fun x hx =>
    ((dm x).mp ((ra_closure_spec_l K close).2.2 D dc subD x hx)).2

/-- 任意相对 Jensen 宏层恰是同一规范有序微层级的一层。 -/
theorem ja_order_rep_l (Z : M.Models ZF) {A a C : M.Domain} (oa : M.IsOrdinal a)
    (h : Ja_value_d A a C) : Ra_order_rep_d A C := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : UnarySchema 1 := { code := closedₛ ra_order_induct_m (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ M.IsOrdinal b → ∀ C, Ja_value_d A b C → Ra_order_rep_d A C := by
    simp only [schema_eval, φ, ra_order_induct_sat_l k]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa C h
  intro b ih
  apply (sat b).mpr
  intro ob V hV
  rcases js_ordinal_cases_l k.1 ob with e | ⟨c, hc, hs⟩ | lim
  · obtain_dep ⟨W, T, hW⟩ := ra_order_value_exists_l K A b
    have q := k.1.eq_of_same_members W V (fun x =>
      iff_of_false ((ra_order_zero_l K e hW).1 x) (ja_zero_l K e hV x))
    exact ⟨b, T, ob, q ▸ hW⟩
  · obtain_dep ⟨U, hU⟩ := ja_value_exists_l K A c
    balance [ra_order_macro_step_l, ((sat c).mp (ih c hc) (ob.mem hc) U hU), ja_successor_l, ob.mem]
  · refine_balance [ra_order_cut_l, ja_value_closed_l, ja_value_trans_l]
    intro x hx
    obtain_dep ⟨c, hc, U, hU, hxU⟩ := (ja_limit_l K lim hV x).mp hx
    obtain_dep ⟨d, T, od, h⟩ := (sat c).mp (ih c hc) (ob.mem hc) U hU
    exact ⟨d, U, ja_value_mem_l K hc hU hV, T, od, h, hxU⟩

/-- 每个层内元素都已出现在属于原层的有序微层中。 -/
theorem ja_order_cover_l (Z : M.Models ZF) {A a C x : M.Domain} (oa : M.IsOrdinal a)
    (hC : Ja_value_d A a C) (hx : M.mem x C) : Ra_order_access_d A C x := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  obtain_dep ⟨b, R, ob, h⟩ := ja_order_rep_l Z oa hC
  have lim : M.IsLimitOrdinal b := by
    rcases ob.classify k.1 with e | ⟨d, od, hs⟩ | lim
    · exact (((ra_order_zero_l K e h).1 x) hx).elim
    · obtain_dep ⟨U, S, hu⟩ := ra_order_value_exists_l K A d
      have uC := ra_order_mem_l K ob hs.predecessor_mem hu h
      have p := ra_order_coherence_l K od hu
      have step := (ra_order_step_correct_l k p.2.1 (ra_order_successor_l K od hs hu h)).1
      exact (KP.mem_irrefl_d k C (ra_micro_closed_l k (ja_value_closed_l K oa hC) uC p.1 step)).elim
    · exact lim
  obtain_dep ⟨d, db, U, S, hu, xu⟩ := (ra_order_limit_l K lim h x).mp hx
  exact ⟨d, U, ra_order_mem_l K ob db hu h, S, ob.mem db, hu, xu⟩

/-- 属于原层的微层及其良序是原层规范良序的初段。 -/
theorem ra_order_inside_l (K : M.Models KPi) {A a b U S C R : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (hu : Ra_order_value_d A a U S)
    (hc : Ra_order_value_d A b C R) (uC : M.mem U C) : Rw_end_d U S C R := by
  let k := (KPi.models_iff_l.mp K).1
  rcases KP.ordinal_trichotomy_l k oa ob with e | lt | lt
  · subst b
    exact (KP.mem_irrefl_d k C ((ra_order_value_unique_l K hu hc).1 ▸ uC)).elim
  · balance [ra_order_end_l]
  · exact (KP.mem_irrefl_d k U ((ra_order_coherence_l K oa hu).1 C (ra_order_mem_l K oa lt hc hu) U uC)).elim

end YesMetaZFC.SetTheory.InnerModel
