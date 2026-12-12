import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 谓词所取的纤维指标

先在层内形成全体纤维，再取其谓词迹，最后用有界分离读出对应指标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ja_measured_fibers_l (Z : M.Models ZF) {U a X D R : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d U a X) (hD : M.mem D X) (hR : M.mem R X) :
    ∃ B, M.mem B X ∧ ∀ t, M.mem t B ↔ M.mem t D ∧ ∃ A, M.mem A U ∧ Rd_fiber_d R t A := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have c := ja_value_closed_l K oa h
  obtain_dep ⟨P, hP, hp⟩ := c.1.exists_l k .fibers hR hD hR
  obtain_dep ⟨Q, hq⟩ := ra_cut_exists_l k U P
  have hQ := c.2 P hP Q hq
  let ρ : Env M 2 := ⟨Fin.cases Q (fun _ => R), fun _ => R⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_fiber0_m (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (rd_fiber0_delta_l ..) }
  have sat t : φ.toUnarySchema.denote ρ t ↔ ∃ A, M.mem A Q ∧ Rd_fiber_d R t A := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, rd_fiber0_sat_l k.1]
    rfl
  obtain_dep ⟨B, hB, hb⟩ := ja_separation_l Z oa h hD φ ρ (Fin.cases hQ (fun _ => hR))
  refine ⟨B, hB, fun t => (hb t).trans ?_⟩
  exact and_congr_right fun ht => (sat t).trans (exists_congr fun A =>
    ⟨fun ⟨ha, hf⟩ => ⟨(hq.1 A ha).2, hf⟩, fun ⟨hu, hf⟩ => ⟨hq.2 A ((hp A).mpr ⟨t, ht, hf⟩) hu, hf⟩⟩)

/-- 从实际函数图同时读出所有被谓词接受的逐点成员迹。 -/
theorem ja_member_fibers_l (Z : M.Models ZF) {U a X D E f : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d U a X) (hD : M.mem D X) (hE : M.mem E X)
    (hf : M.mem f X) :
    ∃ B, M.mem B X ∧
      (∀ y, M.mem y B ↔ M.mem y E ∧ ∃ A, M.mem A U ∧
        ∀ i, M.mem i A ↔ M.mem i D ∧ ∃ z, Rd_entry_d i z f ∧ M.mem y z) ∧
      ∀ y, M.mem y E → ∃ A, M.mem A X ∧
        ∀ i, M.mem i A ↔ M.mem i D ∧ ∃ z, Rd_entry_d i z f ∧ M.mem y z := by
  let k := ZF.modelsKP Z
  have c := (ja_value_closed_l (ZF.models_kpi_l Z) oa h).1
  obtain_dep ⟨V, hV, hv⟩ := c.exists_l k .range hf hf hf
  obtain_dep ⟨P, hP, hprod⟩ := c.exists_l k .prod hD hE hD
  let ρ : Env M 4 := ⟨Fin.cases f (Fin.cases V (Fin.cases E (fun _ => D))), fun _ => D⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
          (.mem (.bound 1) .newest)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i D ∧ ∃ y, M.mem y E ∧
      KPair_d M p i y ∧ ∃ z, M.mem z V ∧ Rd_entry_d i z f ∧ M.mem y z := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair0_sat_l k.1, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨R, hR, hr⟩ := ja_separation_l Z oa h hP φ ρ
    (Fin.cases hf (Fin.cases hV (Fin.cases hE (fun _ => hD))))
  have entry i y (hy : M.mem y E) : Rd_entry_d i y R ↔
      M.mem i D ∧ ∃ z, Rd_entry_d i z f ∧ M.mem y z := by
    constructor
    · rintro ⟨p, hp, hpR⟩
      obtain_dep ⟨j, hj, y', _, hp', z, _, hz, hyz⟩ := (sat p).mp ((hr p).mp hpR).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp' hp
      exact ⟨hj, z, hz, hyz⟩
    · rintro ⟨hi, z, hz, hyz⟩
      obtain ⟨p, hp⟩ := (kp_pair_l k).total i y
      exact ⟨p, hp, (hr p).mpr ⟨(hprod p).mpr ⟨i, y, hi, hy, hp⟩,
        (sat p).mpr ⟨i, hi, y, hy, hp, z, (hv z).mpr ⟨i, hz⟩, hz, hyz⟩⟩⟩
  obtain_dep ⟨B, hB, hb⟩ := ja_measured_fibers_l Z oa h hE hR
  refine ⟨B, hB, fun y => (hb y).trans (and_congr_right fun hy => exists_congr fun A =>
    and_congr_right fun _ => forall_congr' fun i => iff_congr Iff.rfl (entry i y hy)), ?_⟩
  intro y hy
  have hyX := ja_value_trans_l (ZF.models_kpi_l Z) h E hE y hy
  obtain_dep ⟨A, hA, ha⟩ := c.exists_l k .fiber hR hyX hR
  exact ⟨A, hA, fun i => (ha i).trans (entry i y hy)⟩

/-- 用纤维族界定值域，在层内同时收集所有纤维的函数图。 -/
theorem ja_fiber_graph_l (Z : M.Models ZF) {U a X D R : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d U a X) (hD : M.mem D X) (hR : M.mem R X) :
    ∃ f, M.mem f X ∧ Fn0_d D X f ∧
      ∀ i v, Rd_entry_d i v f ↔ M.mem i D ∧ Rd_fiber_d R i v := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have c := (ja_value_closed_l K oa h).1
  have tx := ja_value_trans_l K h
  obtain_dep ⟨B, hB, hb⟩ := c.exists_l k .fibers hR hD hR
  obtain_dep ⟨P, hP, hp⟩ := c.exists_l k .prod hD hB hD
  let ρ : Env M 3 := ⟨Fin.cases B (Fin.cases D (fun _ => R)), fun _ => D⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (rd_fiber0_m (.bound 5) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_fiber0_delta_l ..))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i D ∧ ∃ v, M.mem v B ∧
      KPair_d M p i v ∧ Rd_fiber_d R i v := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l k.1, rd_fiber0_sat_l k.1]
    rfl
  obtain_dep ⟨f, hf, hF⟩ := ja_separation_l Z oa h hP φ ρ (Fin.cases hB (Fin.cases hD (fun _ => hR)))
  have read i v : Rd_entry_d i v f ↔ M.mem i D ∧ Rd_fiber_d R i v := by
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain_dep ⟨j, hj, w, _, hq, hw⟩ := (sat p).mp ((hF p).mp hpf).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hp
      exact ⟨hj, hw⟩
    · rintro ⟨hi, hv⟩
      have hvB := (hb v).mpr ⟨i, hi, hv⟩
      obtain ⟨p, hpair⟩ := (kp_pair_l k).total i v
      exact ⟨p, hpair, (hF p).mpr ⟨(hp p).mpr ⟨i, v, hi, hvB, hpair⟩,
        (sat p).mpr ⟨i, hi, v, hvB, hpair, hv⟩⟩⟩
  refine ⟨f, hf, ⟨?_, ?_, ?_⟩, read⟩
  · intro p hp
    obtain_dep ⟨i, hi, v, hv, hpair, _⟩ := (sat p).mp ((hF p).mp hp).2
    exact ⟨i, hi, v, tx B hB v hv, hpair⟩
  · intro i hi
    obtain ⟨v, hv⟩ := rd_fiber_exists_l k R i
    exact ⟨v, tx B hB v ((hb v).mpr ⟨i, hi, hv⟩), (read i v).mpr ⟨hi, hv⟩⟩
  · intro i _ v _ w _ hv hw
    have hvR := ((read i v).mp hv).2
    have hwR := ((read i w).mp hw).2
    exact k.1.eq_of_same_members v w (fun t => (hvR t).trans (hwR t).symm)

/-- 层内的初段截断函数 i ↦ b∩i。 -/
theorem ja_clip_l (Z : M.Models ZF) {U a X D b : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d U a X) (hD : M.mem D X) (hb : M.mem b X) :
    ∃ f, M.mem f X ∧ Fn0_d D X f ∧
      ∀ i v, Rd_entry_d i v f ↔ M.mem i D ∧ (∀ t, M.mem t v ↔ M.mem t b ∧ M.mem t i) := by
  let k := ZF.modelsKP Z
  have c := (ja_value_closed_l (ZF.models_kpi_l Z) oa h).1
  obtain_dep ⟨P, hP, hp⟩ := c.exists_l k .prod hb hD hb
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => b), fun _ => b⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (.mem (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ t, M.mem t b ∧ ∃ i, M.mem i D ∧
      KPair_d M p t i ∧ M.mem t i := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair0_sat_l k.1]
    rfl
  obtain_dep ⟨R, hR, hr⟩ := ja_separation_l Z oa h hP φ ρ (Fin.cases hD (fun _ => hb))
  have relation t i (hi : M.mem i D) : Rd_entry_d t i R ↔ M.mem t b ∧ M.mem t i := by
    constructor
    · rintro ⟨p, hpair, hpr⟩
      obtain_dep ⟨s, hs, j, _, hq, hsj⟩ := (sat p).mp ((hr p).mp hpr).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hpair
      exact ⟨hs, hsj⟩
    · rintro ⟨ht, hti⟩
      obtain ⟨p, hpair⟩ := (kp_pair_l k).total t i
      exact ⟨p, hpair, (hr p).mpr ⟨(hp p).mpr ⟨t, i, ht, hi, hpair⟩,
        (sat p).mpr ⟨t, ht, i, hi, hpair, hti⟩⟩⟩
  obtain_dep ⟨f, hf, fn, read⟩ := ja_fiber_graph_l Z oa h hD hR
  exact ⟨f, hf, fn, fun i v => (read i v).trans (and_congr_right fun hi =>
    forall_congr' fun t => iff_congr Iff.rfl (relation t i hi))⟩

end YesMetaZFC.SetTheory.InnerModel
