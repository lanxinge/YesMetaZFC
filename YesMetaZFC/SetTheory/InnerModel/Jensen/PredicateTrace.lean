import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded

/-! # 谓词截断与 J[A] 的序数高度 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_closed_congr_l {A B C : M.Domain}
    (h : ∀ x, M.mem x C → ∀ t, M.mem t x → (M.mem t A ↔ M.mem t B)) : Ra_closed_d A C ↔ Ra_closed_d B C := by
  have cut x (hx : M.mem x C) y : Ra_cut_d A x y ↔ Ra_cut_d B x y := by
    simp only [ra_cut_iff_l]
    exact forall_congr' (fun t => iff_congr Iff.rfl (and_congr_right fun ht => h x hx t ht))
  exact ⟨fun h => ⟨h.1, fun x hx y hy => h.2 x hx y ((cut x hx y).mpr hy)⟩,
    fun h => ⟨h.1, fun x hx y hy => h.2 x hx y ((cut x hx y).mp hy)⟩⟩

/-- 闭包只在其成员的元素上读取谓词。 -/
theorem ra_closure_congr_l (K : M.Models KPi) {A B U C : M.Domain}
    (hc : Ra_closure_d A U C)
    (hab : ∀ x, M.mem x C → ∀ t, M.mem t x → (M.mem t A ↔ M.mem t B)) : Ra_closure_d B U C := by
  obtain ⟨D, hd⟩ := ra_closure_exists_l K B U
  have s := ra_closure_spec_l K hc
  have t := ra_closure_spec_l K hd
  have hDC := t.2.2 C ((ra_closed_congr_l hab).mp s.1) s.2.1
  have hCD := s.2.2 D ((ra_closed_congr_l (fun x hx => hab x (hDC x hx))).mpr t.1) t.2.1
  have e : D = C := (KPi.models_iff_l.mp K).1.1.eq_of_same_members D C (fun x => ⟨hDC x, hCD x⟩)
  exact e ▸ hd

theorem ja_step_congr_l (K : M.Models KPi) {A B X Y : M.Domain}
    (hy : Ja_step_d A X Y)
    (hab : ∀ x, M.mem x Y → ∀ t, M.mem t x → (M.mem t A ↔ M.mem t B)) : Ja_step_d B X Y := by
  obtain_dep ⟨S, hs, hy⟩ := hy
  exact ⟨S, hs, ra_closure_congr_l K hy hab⟩

/-- 较早各层及其宏后继相同，便给出同一层值。 -/
theorem ja_value_of_prior_l (K : M.Models KPi) {A B a X : M.Domain} (hX : Ja_value_d A a X)
    (prior : ∀ i, M.mem i a → ∀ U W, Ja_value_d A i U → Ja_step_d A U W →
      Ja_value_d B i U ∧ Ja_step_d B U W) : Ja_value_d B a X := by
  let k := (KPi.models_iff_l.mp K).1
  obtain ⟨Y,hY⟩ := ja_value_exists_l K B a
  have eq : X = Y := k.1.eq_of_same_members X Y fun t => by
    rw [ja_value_equation_l K hX t, ja_value_equation_l K hY t]
    constructor
    · rintro ⟨i,hi,U,hU,W,hW,ht⟩
      have ⟨hu,hw⟩ := prior i hi U W hU hW
      exact ⟨i,hi,U,hu,W,hw,ht⟩
    · rintro ⟨i,hi,U,hU,W,hW,ht⟩
      obtain ⟨V,hV⟩ := ja_value_exists_l K A i
      obtain ⟨Z,hZ⟩ := ja_step_exists_l K A V
      obtain ⟨hv,hz⟩ := prior i hi V Z hV hZ
      obtain rfl := ja_value_unique_l K hU hv
      exact ⟨i,hi,U,hV,Z,hZ,ja_step_unique_l K hW hz ▸ ht⟩
  exact eq.symm ▸ hY

/-- 在第 a 层上相同的谓词给出同一第 a 层及以前的层。 -/
theorem ja_value_congr_l (K : M.Models KPi) {A B a Y : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d A a Y)
    (hab : ∀ t, M.mem t Y → (M.mem t A ↔ M.mem t B)) : Ja_value_d B a Y := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases B (fun _ => A)), fun _ => a⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .imp (Formula.subset .newest (.bound 1))
      (.forallE (.imp (ja_value_m (.bound 4) (.bound 1) .newest) (ja_value_m (.bound 3) (.bound 1) .newest))) }
  have hφ b : φ.denote ρ b ↔ (M.MemberSubset b a → ∀ X, Ja_value_d A b X → Ja_value_d B b X) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_subset_iff, ja_value_sat_l]; rfl
  apply (hφ a).mp (hi φ ρ ?_ a) (fun _ ht => ht) Y hy
  intro b ih
  apply (hφ b).mpr
  intro hba X hx
  have before {c V : M.Domain} (hc : M.mem c b) (hv : Ja_value_d A c V) : Ja_value_d B c V :=
    (hφ c).mp (ih c hc) (oa.transitive c (hba c hc)) V hv
  have step {c V W : M.Domain} (hc : M.mem c b) (hv : Ja_value_d A c V) (hw : Ja_step_d A V W) :
      Ja_step_d B V W := by
    apply ja_step_congr_l K hw
    intro x hx t ht
    exact hab t ((ja_value_equation_l K hy t).mpr
      ⟨c, hba c hc, V, hv, W, hw, ja_step_trans_l K (ja_value_trans_l K hv) hw x hx t ht⟩)
  exact ja_value_of_prior_l K hx (fun _ hc _ _ hv hw => ⟨before hc hv,step hc hv hw⟩)

theorem ja_value_trace_l (K : M.Models KPi) {A B a Y : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d A a Y) (hb : Ra_cut_d A Y B) : Ja_value_d B a Y :=
  ja_value_congr_l K oa hy (fun t ht => ⟨fun h => hb.2 t ht h, fun h => (hb.1 t h).2⟩)

theorem ja_next_trace_l (K : M.Models KPi) {A X Y : M.Domain}
    (hy : Ja_step_d A X Y) : ∃ B, M.mem B Y ∧ Ra_cut_d A X B := by
  obtain ⟨B, hb⟩ := ra_cut_exists_l (KPi.models_iff_l.mp K).1 A X
  have h := ja_step_spec_l K hy
  exact ⟨B, h.1.2 X h.2.2 B hb, hb⟩

private theorem ja_step_empty_l (K : M.Models KPi) {A X Y : M.Domain}
    (ha : ∀ t, ¬ M.mem t A) (hy : Ja_step_d A X Y) : Jh_step_d X Y := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨S, hs, hy⟩ := hy
  obtain ⟨C, hc⟩ := rd_closure_exists_l K S
  have r := ra_closure_spec_l K hy
  have p := rd_closure_spec_l K hc
  have closed : Ra_closed_d A C := by
    refine ⟨p.1, fun x hx y hy => p.1 .diff x x x hx hx hx y ?_⟩
    intro t
    exact ⟨fun ht => (ha t ((hy.1 t ht).2)).elim, fun ht => (ht.2 ht.1).elim⟩
  have e := h.1.eq_of_same_members C Y (fun t =>
    ⟨p.2.2 Y r.1.1 r.2.1 t, r.2.2 C closed p.2.1 t⟩)
  exact ⟨S, hs, e ▸ hc⟩

/-- 空谓词的第 a 层与普通 Jensen 层逐层相同。 -/
theorem ja_empty_l (K : M.Models KPi) {A a Y : M.Domain}
    (ha : ∀ t, ¬ M.mem t A) (hy : Ja_value_d A a Y) : Jh_value_d a Y := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : UnarySchema 1 := { code := closedₛ .forallE (.imp
    (ja_value_m (.bound 2) (.bound 1) .newest) (jh_value_m (.bound 1) .newest)) }
  have sat b : φ.denote ρ b ↔ ∀ X, Ja_value_d A b X → Jh_value_d b X := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ja_value_sat_l, jh_value_sat_l]; rfl
  apply (sat a).mp (hi φ ρ ?_ a) Y hy
  intro b ih
  apply (sat b).mpr
  intro X hx
  obtain ⟨U, hu⟩ := jh_value_exists_l K b
  have e : X = U := by
    apply h.1.eq_of_same_members; intro t
    rw [ja_value_equation_l K hx t, jh_value_equation_l K hu t]
    constructor
    · rintro ⟨c, hc, V, hv, W, hw, ht⟩
      exact ⟨c, hc, V, (sat c).mp (ih c hc) V hv, W, ja_step_empty_l K ha hw, ht⟩
    · rintro ⟨c, hc, V, hv, W, hw, ht⟩
      obtain ⟨Z, hz⟩ := ja_value_exists_l K A c
      have e := jh_value_unique_l K hv ((sat c).mp (ih c hc) Z hz); subst V
      obtain ⟨Q, hq⟩ := ja_step_exists_l K A Z
      have e := jh_step_unique_l K hw (ja_step_empty_l K ha hq); subst W
      exact ⟨c, hc, Z, hz, Q, hq, ht⟩
  exact e.symm ▸ hu

theorem ja_value_ordinals_l (K : M.Models KPi) {A a Y : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d A a Y) : M.MemberSubset a Y := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : UnarySchema 1 := { code := closedₛ .imp (KP.ord0_m .newest) (.forallE (.imp
    (ja_value_m (.bound 2) (.bound 1) .newest) (Formula.subset (.bound 1) .newest))) }
  have hφ b : φ.denote ρ b ↔ (M.IsOrdinal b → ∀ X, Ja_value_d A b X → M.MemberSubset b X) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff,
      KP.ord0_sat_l h, Formula.satisfies_subset_iff, ja_value_sat_l]; rfl
  apply (hφ a).mp (hi φ ρ ?_ a) oa Y hy
  intro b ih
  apply (hφ b).mpr
  intro ob V hv c hc
  have oc := ob.mem hc
  obtain ⟨X, hx⟩ := ja_value_exists_l K A c
  obtain ⟨Z, hz⟩ := ja_step_exists_l K A X
  have spec := ja_step_spec_l K hz
  let ψ : Delta0UnarySchema 0 := { code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _ }
  obtain_dep ⟨D, hd, hD⟩ := rd_bounded_filter_l h spec.1.1
    (ja_step_trans_l K (ja_value_trans_l K hx) hz) spec.2.2 (ja_value_trans_l K hx)
    ψ (jh_env_l c) (fun i => i.elim0)
  have ords t : M.mem t D ↔ M.mem t X ∧ M.IsOrdinal t :=
    (hD t).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l h _ _)
  have od := KP.ordinal_of_transitive_l h (A := D) (fun t ht z hz => (ords z).mpr
    ⟨ja_value_trans_l K hx t ((ords t).mp ht).1 z hz, ((ords t).mp ht).2.mem hz⟩)
    (fun t ht => ((ords t).mp ht).2)
  have sub : M.MemberSubset c D := fun t ht => (ords t).mpr ⟨(hφ c).mp (ih c hc) oc X hx t ht, oc.mem ht⟩
  have hcZ : M.mem c Z := by
    rcases KP.ordinal_trichotomy_l h oc od with e | hcD | hDc
    · exact e.symm ▸ hd
    · exact spec.2.1 c ((ords c).mp hcD).1
    · exact (KP.mem_irrefl_d h D (sub D hDc)).elim
  exact (ja_value_equation_l K hv c).mpr ⟨c, hc, X, hx, Z, hz, hcZ⟩

end YesMetaZFC.SetTheory.InnerModel
