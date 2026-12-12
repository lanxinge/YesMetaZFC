import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage

/-! # 带谓词 Jensen 微后继的局部性

把谓词交集族写成受限成员图的纤维族。整个微后继因此仍是原闭包内的
一个集合，这一结论也适用于尚未满足收集公理的层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_extend_congr_l (h : M.Models KP) {A B U V Y : M.Domain}
    (same : ∀ x, M.mem x U → ∀ t, M.mem t x → (M.mem t A ↔ M.mem t B)) :
    Ra_extend_d A U V Y ↔ Ra_extend_d B U V Y := by
  rw [ra_extend_iff_l h, ra_extend_iff_l h]
  unfold Ra_value_d
  refine forall_congr' fun y => iff_congr Iff.rfl (or_congr_right (exists_congr fun x => and_congr_right fun hx => ?_))
  rw [ra_cut_iff_l, ra_cut_iff_l]
  exact forall_congr' fun t => iff_congr Iff.rfl (and_congr_right fun ht => same x hx t ht)

theorem ra_extend_trace_l (h : M.Models KP) {A B U V Y : M.Domain} (hu : M.TransitiveSet U)
    (hb : Ra_cut_d A U B) : Ra_extend_d A U V Y ↔ Ra_extend_d B U V Y :=
  ra_extend_congr_l h (fun x hx t ht =>
    (((ra_cut_iff_l.mp hb) t).trans (and_iff_right (hu x hx t ht))).symm)

theorem ra_cut_family_l (h : M.Models KP) {A C U : M.Domain} (hc : Ra_closed_d A C)
    (hU : M.mem U C) (hu : M.TransitiveSet U) :
    ∃ P, M.mem P C ∧ ∀ y, M.mem y P ↔ Ra_value_d A U y := by
  obtain ⟨B, hb⟩ := ra_cut_exists_l h A U
  have hBC := hc.2 U hU B hb
  obtain_dep ⟨R, hRC, hr⟩ := hc.1.exists_l h .mem hU hU hU
  obtain_dep ⟨Q, hQC, hq⟩ := hc.1.exists_l h .prod hBC hU hU
  obtain_dep ⟨D, hDC, hd⟩ := hc.1.exists_l h .diff hRC hQC hRC
  obtain_dep ⟨S, hSC, hs⟩ := hc.1.exists_l h .diff hRC hDC hRC
  have pick p : M.mem p S ↔ M.mem p R ∧ M.mem p Q := by
    classical
    have hd' : M.mem p D ↔ M.mem p R ∧ ¬ M.mem p Q := hd p
    have hs' : M.mem p S ↔ M.mem p R ∧ ¬ M.mem p D := hs p
    exact hs'.trans ⟨fun ⟨hr, hz⟩ => ⟨hr, Classical.byContradiction (fun h => hz (hd'.mpr ⟨hr, h⟩))⟩,
      fun ⟨hr, hq⟩ => ⟨hr, fun h => ((hd'.mp h).2 hq)⟩⟩
  have pr {p z x : M.Domain} (hp : KPair_d M p z x) :
      M.mem p S ↔ M.mem z U ∧ M.mem x U ∧ M.mem z x ∧ M.mem z A := by
    refine (pick p).trans ?_
    constructor
    · intro e
      obtain_dep ⟨v, w, hv, hw, hvw, hpair⟩ := (hr p).mp e.1
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpair hp
      obtain_dep ⟨v, w, hvB, _, hpair⟩ := (hq p).mp e.2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpair hp
      exact ⟨hv, hw, hvw, (hb.1 _ hvB).2⟩
    · rintro ⟨hz, hx, hzx, hza⟩
      exact ⟨(hr p).mpr ⟨z, x, hz, hx, hzx, hp⟩, (hq p).mpr ⟨z, x, hb.2 z hz hza, hx, hp⟩⟩
  have fiber {x : M.Domain} (hx : M.mem x U) (z : M.Domain) :
      Rd_entry_d z x S ↔ M.mem z x ∧ M.mem z A := by
    constructor
    · rintro ⟨p, hp, hs⟩
      exact ((pr hp).mp hs).2.2
    · rintro ⟨hz, ha⟩
      obtain ⟨p, hp⟩ := (kp_pair_l h).total z x
      exact ⟨p, hp, (pr hp).mpr ⟨hu x hx z hz, hx, hz, ha⟩⟩
  obtain_dep ⟨P, hPC, hp⟩ := hc.1.exists_l h .fibers hSC hU hSC
  exact ⟨P, hPC, fun y => (hp y).trans (exists_congr fun x => and_congr_right fun hx =>
    (forall_congr' fun z => iff_congr Iff.rfl (fiber hx z)).trans ra_cut_iff_l.symm)⟩

theorem ra_step_closed_l (h : M.Models KP) {A C U Y : M.Domain} (hc : Ra_closed_d A C)
    (hU : M.mem U C) (hu : M.TransitiveSet U) (hy : Ra_step_d A U Y) : M.mem Y C := by
  obtain ⟨V, hv⟩ := rd_step_exists_l h U
  obtain_dep ⟨P, hpC, hp⟩ := ra_cut_family_l h hc hU hu
  obtain_dep ⟨W, hwC, hw⟩ := hc.1.union_l h (rd_step_closed_l h hc.1 hU hu hv) hpC
  have e : W = Y := h.1.eq_of_same_members W Y (fun t => (hw t).trans
    ((or_congr (hv t) (hp t)).trans (or_assoc.trans (hy t).symm)))
  exact e ▸ hwC

variable (h : M.Models KP) in
set_predicate Ra_micro_d / ra_micro_m (A X Y) in M using h, h.1 :=
  ⟪∃ S V, KP.succ0_sat_l(S, X) ∧ rd_step_sat_l(S, V) ∧ Ra_extend_d(A, S, V, Y)⟫

theorem ra_micro_iff_l (h : M.Models KP) {A X Y : M.Domain} :
    Ra_micro_d A X Y ↔ ∃ S, M.SuccessorOf S X ∧ Ra_step_d A S Y := by
  constructor
  · rintro ⟨S, V, hs, hv, hy⟩
    exact ⟨S, hs, (ra_step_iff_l h hv).mp hy⟩
  · rintro ⟨S, hs, hy⟩
    obtain ⟨V, hv⟩ := rd_step_exists_l h S
    exact ⟨S, V, hs, hv, (ra_step_iff_l h hv).mpr hy⟩

theorem ra_micro_exists_l (h : M.Models KP) (A X : M.Domain) : ∃ Y, Ra_micro_d A X Y := by
  obtain ⟨S, hs⟩ := KP.exists_insert h X X
  obtain ⟨V, hv⟩ := rd_step_exists_l h S
  obtain ⟨Y, hy⟩ := ra_extend_exists_l h A S V
  exact ⟨Y, S, V, fun t => (hs t).trans (or_congr_right
    ⟨fun e => e ▸ (fun _ => Iff.rfl), h.1.eq_of_same_members _ _⟩), hv, hy⟩

theorem ra_micro_unique_l (h : M.Models KP) {A X Y Z : M.Domain}
    (hy : Ra_micro_d A X Y) (hz : Ra_micro_d A X Z) : Y = Z := by
  obtain_dep ⟨S, hs, hy⟩ := (ra_micro_iff_l h).mp hy
  obtain_dep ⟨T, ht, hz⟩ := (ra_micro_iff_l h).mp hz
  have e := Structure.SuccessorOf.eq h.1 hs ht; subst T
  exact h.1.eq_of_same_members Y Z (fun t => (hy t).trans (hz t).symm)

theorem ra_micro_spec_l (h : M.Models KP) {A X Y : M.Domain} (hy : Ra_micro_d A X Y) :
    M.MemberSubset X Y ∧ M.mem X Y := by
  obtain_dep ⟨S, hs, hy⟩ := (ra_micro_iff_l h).mp hy
  exact ⟨fun t ht => (hy t).mpr (Or.inl ((hs t).mpr (Or.inl ht))),
    (hy X).mpr (Or.inl hs.predecessor_mem)⟩

theorem ra_succ_trans_l (h : Extensional M) {X S : M.Domain} (hx : M.TransitiveSet X)
    (hs : M.SuccessorOf S X) : M.TransitiveSet S := by
  intro x hxS t ht
  apply (hs t).mpr; apply Or.inl
  exact ((hs x).mp hxS).elim (fun h => hx x h t ht) (fun e => h.eq_of_same_members x X e ▸ ht)

theorem ra_micro_trans_l (h : M.Models KP) {A X Y : M.Domain} (hx : M.TransitiveSet X)
    (hy : Ra_micro_d A X Y) : M.TransitiveSet Y := by
  obtain_dep ⟨S, hs, hy⟩ := (ra_micro_iff_l h).mp hy
  balance [ra_step_trans_l, ra_succ_trans_l, h.1]

theorem ra_micro_closed_l (h : M.Models KP) {A C X Y : M.Domain} (hc : Ra_closed_d A C)
    (hX : M.mem X C) (hx : M.TransitiveSet X) (hy : Ra_micro_d A X Y) : M.mem Y C := by
  obtain_dep ⟨S, hs, hy⟩ := (ra_micro_iff_l h).mp hy
  balance [ra_step_closed_l, rd_succ_closed_l, ra_succ_trans_l, hc.1, h.1]

end YesMetaZFC.SetTheory.InnerModel
