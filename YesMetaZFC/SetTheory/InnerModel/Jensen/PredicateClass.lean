import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 任意原公式谓词的 Jensen 后继及内部递归 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private noncomputable def ra_rank_query_l (k : Rd_sym) : UnarySchema 3 :=
  { code := closedₛ rd_graph_m k (.bound 3) (.bound 2) (.bound 1) .newest }

/-- 每个初始集有一个同时容纳所有谓词闭包的秩界。 -/
private theorem ra_rank_cover_l (Z : M.Models ZF) (X : M.Domain) :
    ∃ β C, V_d (kp_pair_l (ZF.modelsKP Z)) β C ∧ M.mem X C ∧ Rd_closed_d C := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  let Φ : Lr_family := rd_menu_l.map (fun k => ⟨3, ra_rank_query_l k⟩)
  obtain_dep ⟨β, C, hc, _, hx, hr⟩ := ZF.lr_closed_layer_l I Z hw Φ X
  refine ⟨β, C, hc, hx, fun k a b c ha hb hc' v hv => ?_⟩
  let ρ : Env M 3 := ⟨Fin.cases c (Fin.cases b (fun _ => a)), fun _ => a⟩
  have sat y : (ra_rank_query_l k).denote ρ y ↔ Rd_fun_d k a b c y := by
    simp only [schema_read, ra_rank_query_l, rd_graph_sat_l h]
    rfl
  have box : Lr_bound_d (ra_rank_query_l k) C C :=
    hr ⟨3, ra_rank_query_l k⟩ (List.mem_map.mpr ⟨k, rd_menu_mem_l k, rfl⟩)
  obtain ⟨y, hy, hy'⟩ := box ρ (Fin.cases hc' (Fin.cases hb (fun _ => ha))) ⟨v, (sat v).mpr hv⟩
  exact rd_fun_unique_l h.1 ((sat y).mp hy') hv ▸ hy

section
variable (h : M.Models KP) {n : Nat} (φ : UnarySchema n)

set_predicate Jp_step_d / jp_step_m (p:assign[n] X Y) in M using h, φ :=
  ⟪∃ A, ja_step_sat_l(A, X, Y) ∧
    ∀ x ∈ Y, ∀ t ∈ x, t ∈ A ↔ pred_sat_l(p, t)⟫

set_predicate Jp_value_d / jp_value_m (p:assign[n] a Y) in M using φ :=
  ⟪∃ A, Ja_value_d(A, a, Y) ∧ ∀ t ∈ Y, t ∈ A ↔ pred_sat_l(p, t)⟫

end

variable {n : Nat} {φ : UnarySchema n} {ρ : Env M n}

theorem jp_step_exists_l (Z : M.Models ZF) (φ : UnarySchema n) (ρ : Env M n) (X : M.Domain) :
    ∃ Y, Jp_step_d φ ρ X Y := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨β, C, hc, hx, hr⟩ := ra_rank_cover_l Z X
  obtain ⟨A, ha⟩ := ZF.separation_exists_d Z φ ρ C
  obtain ⟨Y, hy⟩ := ja_step_exists_l K A X
  refine ⟨Y, A, hy, ?_⟩
  have closed : Ra_closed_d A C := ⟨hr, fun x hx y hy =>
    v_subset_mem_l (kp_pair_l h) hc hx (fun t ht => (hy.1 t ht).1)⟩
  have sub := ja_step_le_l K (v_transitive_l (kp_pair_l h) hc X hx) hx closed hy
  intro x hx t ht
  exact (ha t).trans (and_iff_right (v_transitive_l (kp_pair_l h) hc x (sub x hx) t ht))

theorem jp_step_unique_l (K : M.Models KPi) {X Y W : M.Domain}
    (hy : Jp_step_d φ ρ X Y) (hw : Jp_step_d φ ρ X W) : Y = W := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨A, hy, ha⟩ := hy
  obtain_dep ⟨B, hw, hb⟩ := hw
  obtain ⟨U, hu⟩ := KP.exists_union h Y
  obtain ⟨V, hv⟩ := KP.exists_union h W
  obtain ⟨P, hp⟩ := KP.intersection_exists_d h A U
  obtain ⟨Q, hq⟩ := KP.intersection_exists_d h B V
  obtain ⟨C, hc⟩ := KP.exists_unionOfTwo h P Q
  have cutA t (ht : M.mem t U) : M.mem t A ↔ φ.denote ρ t := by
    obtain_dep ⟨x, hx, ht⟩ := (hu t).mp ht
    balance [ha]
  have cutB t (ht : M.mem t V) : M.mem t B ↔ φ.denote ρ t := by
    obtain_dep ⟨x, hx, ht⟩ := (hv t).mp ht
    balance [hb]
  have left x (hx : M.mem x Y) t (ht : M.mem t x) : M.mem t A ↔ M.mem t C := by
    rw [hc t, hp t, hq t]
    exact ⟨fun h => Or.inl ⟨h, (hu t).mpr ⟨x, hx, ht⟩⟩,
      fun h => h.elim And.left (fun h => (ha x hx t ht).mpr ((cutB t h.2).mp h.1))⟩
  have right x (hx : M.mem x W) t (ht : M.mem t x) : M.mem t B ↔ M.mem t C := by
    rw [hc t, hp t, hq t]
    exact ⟨fun h => Or.inr ⟨h, (hv t).mpr ⟨x, hx, ht⟩⟩,
      fun h => h.elim (fun h => (hb x hx t ht).mpr ((cutA t h.2).mp h.1)) And.left⟩
  balance [ja_step_unique_l, ja_step_congr_l]

private noncomputable def jp_params_l (n d : Nat) : Fin n → Term (n + d) :=
  fun i => .bound ⟨i.val + d, by omega⟩

private theorem jp_params_env_l (ρ : Env M n) (X Y : M.Domain) :
    (⟨fun i => (jp_params_l n 2 i).eval ((ρ.push X).push Y), ((ρ.push X).push Y).free⟩ : Env M n) = ρ := by
  rw [Env.mk.injEq]
  exact ⟨funext (fun i => rfl), rfl⟩

private noncomputable def jp_step_s (φ : UnarySchema n) : BinarySchema n := {
  code := closedₛ[jp_step_m_freeClosed φ _ _ _ (fun _ => rfl) rfl rfl]
    jp_step_m φ (jp_params_l n 2) (.bound 1) .newest }

private theorem jp_step_schema_l (h : M.Models KP) (φ : UnarySchema n) (ρ : Env M n) (X Y : M.Domain) :
    (jp_step_s φ).denote ρ X Y ↔ Jp_step_d φ ρ X Y := by
  simp only [schema_read, jp_step_s, jp_step_sat_l h, jp_params_env_l]
  rfl

section
variable (h : M.Models KP) (φ : UnarySchema n)

private set_predicate Jp_op_d / jp_op_m (p:assign[n] H Y) in M using h, φ :=
  ⟪∃ R P, rd_graph_sat_l[Rd_sym.range] (H, H, H, R) ∧
    (∀ W, W ∈ P ↔ ∃ X ∈ R, Jp_step_d(p, X, W)) ∧ rd_graph_sat_l[Rd_sym.union] (P, P, P, Y)⟫

end

private noncomputable def jp_op_s (φ : UnarySchema n) : BinarySchema n := {
  code := closedₛ[jp_op_m_freeClosed φ _ _ _ (fun _ => rfl) rfl rfl]
    jp_op_m φ (jp_params_l n 2) (.bound 1) .newest }

private theorem jp_op_schema_l (h : M.Models KP) (φ : UnarySchema n) (ρ : Env M n) (F Y : M.Domain) :
    (jp_op_s φ).denote ρ F Y ↔ Jp_op_d φ ρ F Y := by
  simp only [schema_read, jp_op_s, jp_op_sat_l h, jp_params_env_l]
  rfl

private theorem jp_op_func_l (Z : M.Models ZF) (φ : UnarySchema n) (ρ : Env M n) (F : M.Domain) :
    ∃ Y, (jp_op_s φ).denote ρ F Y ∧ ∀ W, (jp_op_s φ).denote ρ F W → W = Y := by
  let h := ZF.modelsKP Z
  obtain ⟨R, hr⟩ := rd_fun_exists_l h .range F F F
  obtain ⟨P, hp⟩ := ZF.exists_functionalImage Z (jp_step_s φ) ρ R
    (fun X _ => (jp_step_exists_l Z φ ρ X).imp (fun Y => (jp_step_schema_l h φ ρ X Y).mpr))
    (fun X Y W hy hw => jp_step_unique_l (ZF.models_kpi_l Z) ((jp_step_schema_l h φ ρ X Y).mp hy)
      ((jp_step_schema_l h φ ρ X W).mp hw))
  have image W : M.mem W P ↔ ∃ X, M.mem X R ∧ Jp_step_d φ ρ X W :=
    (hp W).trans (exists_congr fun X => and_congr_right fun _ => jp_step_schema_l h φ ρ X W)
  obtain ⟨Y, hy⟩ := rd_fun_exists_l h .union P P P
  refine ⟨Y, (jp_op_schema_l h φ ρ F Y).mpr ⟨R, P, hr, image, hy⟩, fun W hw => ?_⟩
  obtain_dep ⟨R', P', hr', hp', hw⟩ := (jp_op_schema_l h φ ρ F W).mp hw
  have e := rd_fun_unique_l h.1 hr' hr; subst R'
  have e := h.1.eq_of_same_members P' P (fun x => (hp' x).trans (image x).symm); subst P'
  exact rd_fun_unique_l h.1 hw hy

private theorem jp_op_equation_l (h : M.Models KP) {F Y : M.Domain} (hy : (jp_op_s φ).denote ρ F Y) (t : M.Domain) :
    M.mem t Y ↔ ∃ b X W, Rd_entry_d b X F ∧ Jp_step_d φ ρ X W ∧ M.mem t W := by
  obtain_dep ⟨R, P, hr, hp, hy⟩ := (jp_op_schema_l h φ ρ F Y).mp hy
  rw [hy t]
  change (∃ W, M.mem W P ∧ M.mem t W) ↔ _
  constructor
  · rintro ⟨W, hw, ht⟩
    obtain_dep ⟨X, hx, hs⟩ := (hp W).mp hw
    obtain ⟨b, hb⟩ := (hr X).mp hx
    exact ⟨b, X, W, hb, hs, ht⟩
  · rintro ⟨b, X, W, hb, hs, ht⟩
    exact ⟨W, (hp W).mpr ⟨X, (hr X).mpr ⟨b, hb⟩, hs⟩, ht⟩

/-- 先构造类算子的真实超限历史，再在第 a 层截取原谓词，核对两套历史的层值。 -/
theorem jp_value_exists_l (Z : M.Models ZF) (φ : UnarySchema n) (ρ : Env M n) {a : M.Domain}
    (oa : M.IsOrdinal a) : ∃ Y, Jp_value_d φ ρ a Y := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l h
  let ψ := (jp_op_s φ).transfiniteRecursion kpair_convention_l
  have hrec b X : ψ.denote ρ b X ↔ M.IsRecursionValue I ((jp_op_s φ).denote ρ) b X :=
    Formula.denote_transfiniteRecursion_iff I h.1 ρ (jp_op_s φ) b X
  let p := jp_params_l n 2
  let f : Formula 1 (n + 1) := .forallE
    (.imp (binary_pred_m ψ p (.bound 1) .newest) (jp_value_m φ p (.bound 1) .newest))
  have cf : f.FreeClosed := ⟨binary_pred_closed_l _ _ _ _ (fun _ => rfl) rfl rfl,
    jp_value_m_freeClosed _ _ _ _ (fun _ => rfl) rfl rfl⟩
  let θ : UnarySchema n := { code := closedₛ[cf] f }
  have sat b : θ.denote ρ b ↔ ∀ X, M.IsRecursionValue I ((jp_op_s φ).denote ρ) b X → Jp_value_d φ ρ b X := by
    simp only [schema_read, θ, f, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      binary_pred_sat_l, jp_value_sat_l, p, jp_params_env_l, Definitional.Term.eval_newest,
      hrec]
    rfl
  have all := (KPi.models_iff_l.mp K).2 θ ρ (by
    intro b ih
    apply (sat b).mpr
    rintro Y ⟨F, hf, hy⟩
    obtain ⟨B, hB⟩ := ZF.separation_exists_d Z φ ρ Y
    have prev {c X : M.Domain} (e : Rd_entry_d c X F) : Jp_value_d φ ρ c X := by
      have hc := (hf.1.2.2 c).mpr ⟨X, e⟩
      exact (sat c).mp (ih c hc) X (hf.recursionValue_of_pairMember hc e)
    have eqn {c X W : M.Domain} (e : Rd_entry_d c X F) (s : Jp_step_d φ ρ X W) :
        Ja_value_d B c X ∧ Ja_step_d B X W := by
      obtain_dep ⟨A, hv, ha⟩ := prev e
      have hs := ja_value_trans_l K hv
      obtain_dep ⟨D, hw, hd⟩ := s
      have sw := ja_step_spec_l K hw
      have sub : M.MemberSubset W Y := fun t ht => (jp_op_equation_l h hy t).mpr ⟨c, X, W, e, ⟨D, hw, hd⟩, ht⟩
      have inc : M.MemberSubset X Y := fun t ht => sub t (sw.2.1 t ht)
      have oc := hf.1.1.mem ((hf.1.2.2 c).mpr ⟨X, e⟩)
      refine ⟨ja_value_congr_l K oc hv (fun t ht => (ha t ht).trans ((hB t).trans (and_iff_right (inc t ht))).symm),
        ja_step_congr_l K hw ?_⟩
      intro x hx t ht
      exact (hd x hx t ht).trans ((hB t).trans
        (and_iff_right (sub t (ja_step_trans_l K hs hw x hx t ht)))).symm
    obtain ⟨U, hu⟩ := ja_value_exists_l K B b
    have e : Y = U := by
      apply h.1.eq_of_same_members; intro t
      rw [jp_op_equation_l h hy t, ja_value_equation_l K hu t]
      constructor
      · rintro ⟨c, X, W, e, hs, ht⟩
        obtain ⟨hx, hw⟩ := eqn e hs
        exact ⟨c, (hf.1.2.2 c).mpr ⟨X, e⟩, X, hx, W, hw, ht⟩
      · rintro ⟨c, hc, X, hx, W, hw, ht⟩
        obtain ⟨X', he⟩ := (hf.1.2.2 c).mp hc
        obtain ⟨W', hs⟩ := jp_step_exists_l Z φ ρ X'
        obtain ⟨hx', hw'⟩ := eqn he hs
        have e := ja_value_unique_l K hx hx'; subst X'
        have e := ja_step_unique_l K hw hw'; subst W'
        exact ⟨c, X, W, he, hs, ht⟩
    exact ⟨B, e.symm ▸ hu, fun t ht => (hB t).trans (and_iff_right ht)⟩)
  obtain ⟨Y, hy⟩ := ZF.recursionValue_exists Z I ρ (jp_op_s φ) (fun F _ => jp_op_func_l Z φ ρ F) oa
  exact ⟨Y, (sat a).mp (all a) Y hy⟩

/-- 任意两个实际谓词切片给出同一类层值。 -/
theorem jp_value_unique_l (K : M.Models KPi) {a Y W : M.Domain} (oa : M.IsOrdinal a)
    (hy : Jp_value_d φ ρ a Y) (hw : Jp_value_d φ ρ a W) : Y = W := by
  obtain_dep ⟨A, hy, ha⟩ := hy
  obtain_dep ⟨B, hw, hb⟩ := hw
  let h := (KPi.models_iff_l.mp K).1
  obtain ⟨P, hp⟩ := KP.intersection_exists_d h A Y
  obtain ⟨Q, hq⟩ := KP.intersection_exists_d h B W
  obtain ⟨C, hc⟩ := KP.exists_unionOfTwo h P Q
  have left t (ht : M.mem t Y) : M.mem t A ↔ M.mem t C := by
    rw [hc t, hp t, hq t]
    exact ⟨fun h => Or.inl ⟨h, ht⟩, fun h => h.elim And.left (fun h => (ha t ht).mpr ((hb t h.2).mp h.1))⟩
  have right t (ht : M.mem t W) : M.mem t B ↔ M.mem t C := by
    rw [hc t, hp t, hq t]
    exact ⟨fun h => Or.inr ⟨h, ht⟩, fun h => h.elim (fun h => (hb t ht).mpr ((ha t h.2).mp h.1)) And.left⟩
  balance [ja_value_unique_l, ja_value_congr_l]

theorem jp_value_equation_l (K : M.Models KPi) {a Y : M.Domain} (oa : M.IsOrdinal a)
    (hy : Jp_value_d φ ρ a Y) (t : M.Domain) : M.mem t Y ↔
      ∃ b, M.mem b a ∧ ∃ X, Jp_value_d φ ρ b X ∧ ∃ W, Jp_step_d φ ρ X W ∧ M.mem t W := by
  obtain_dep ⟨A, hy, ha⟩ := hy
  have prior {b X : M.Domain} (hb : M.mem b a) (hx : Ja_value_d A b X) : Jp_value_d φ ρ b X :=
    ⟨A, hx, fun t ht => ha t (ja_value_mono_l K (oa.transitive b hb) hx hy t ht)⟩
  have step {b X W : M.Domain} (hb : M.mem b a) (hx : Ja_value_d A b X) (hw : Ja_step_d A X W) :
      Jp_step_d φ ρ X W := by
    refine ⟨A, hw, fun x hx' t ht => ha t ?_⟩
    exact (ja_value_equation_l K hy t).mpr
      ⟨b, hb, X, hx, W, hw, ja_step_trans_l K (ja_value_trans_l K hx) hw x hx' t ht⟩
  rw [ja_value_equation_l K hy t]
  constructor
  · rintro ⟨b, hb, X, hx, W, hw, ht⟩
    exact ⟨b, hb, X, prior hb hx, W, step hb hx hw, ht⟩
  · rintro ⟨b, hb, X, hx, W, hw, ht⟩
    obtain ⟨X', hx'⟩ := ja_value_exists_l K A b
    have e := jp_value_unique_l K (oa.mem hb) hx (prior hb hx'); subst X'
    obtain ⟨W', hw'⟩ := ja_step_exists_l K A X
    have e := jp_step_unique_l K hw (step hb hx' hw'); subst W'
    exact ⟨b, hb, X, hx', W, hw', ht⟩

theorem jp_successor_l (K : M.Models KPi) {a s X Y : M.Domain} (oa : M.IsOrdinal a)
    (hs : M.SuccessorOf s a) (hx : Jp_value_d φ ρ a X) (hy : Jp_value_d φ ρ s Y) : Jp_step_d φ ρ X Y := by
  obtain_dep ⟨A, hy, ha⟩ := hy
  obtain ⟨V, hv⟩ := ja_value_exists_l K A a
  have step := ja_successor_l K oa hs hv hy
  have prop := ja_step_spec_l K step
  have e := jp_value_unique_l K oa hx ⟨A, hv, fun t ht => ha t (prop.2.1 t ht)⟩
  subst V
  exact ⟨A, step, fun x hx t ht => ha t (ja_value_trans_l K hy x hx t ht)⟩

theorem jp_limit_l (K : M.Models KPi) {a Y : M.Domain} (oa : M.IsLimitOrdinal a)
    (hy : Jp_value_d φ ρ a Y) (t : M.Domain) : M.mem t Y ↔
      ∃ b, M.mem b a ∧ ∃ X, Jp_value_d φ ρ b X ∧ M.mem t X := by
  obtain_dep ⟨A, hy, ha⟩ := hy
  have prior {b X : M.Domain} (hb : M.mem b a) (hx : Ja_value_d A b X) : Jp_value_d φ ρ b X :=
    ⟨A, hx, fun t ht => ha t (ja_value_mono_l K (oa.1.transitive b hb) hx hy t ht)⟩
  rw [ja_limit_l K oa hy t]
  constructor
  · rintro ⟨b, hb, X, hx, ht⟩
    exact ⟨b, hb, X, prior hb hx, ht⟩
  · rintro ⟨b, hb, X, hx, ht⟩
    obtain ⟨U, hu⟩ := ja_value_exists_l K A b
    have e := jp_value_unique_l K (oa.1.mem hb) hx (prior hb hu); subst U
    exact ⟨b, hb, X, hu, ht⟩

section
variable (h : M.Models KP) (φ : UnarySchema n)

/-- 类谓词层的并类。 -/
set_predicate Lp_d / lp_m (p:assign[n] x) in M using h, φ :=
  ⟪∃ a Y, KP.ord0_sat_l(a) ∧ Jp_value_d(p, a, Y) ∧ x ∈ Y⟫

end

theorem lp_transitive_l (K : M.Models KPi) {x y : M.Domain} (hx : Lp_d φ ρ x) (hy : M.mem y x) : Lp_d φ ρ y := by
  obtain_dep ⟨a, Y, oa, ⟨A, hY, hA⟩, hx⟩ := hx
  exact ⟨a, Y, oa, ⟨A, hY, hA⟩, ja_value_trans_l K hY x hx y hy⟩

theorem lp_ordinal_l (Z : M.Models ZF) {a : M.Domain} (oa : M.IsOrdinal a) : Lp_d φ ρ a := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨s, os, hs⟩ := KP.ordinal_successor_l h oa
  obtain_dep ⟨Y, A, hy, ha⟩ := jp_value_exists_l Z φ ρ os
  exact ⟨s, Y, os, ⟨A, hy, ha⟩, ja_value_ordinals_l K os hy a hs.predecessor_mem⟩

/-- 类谓词在并类上是相容的，每个内部集合的谓词迹仍属于同一个层。 -/
theorem lp_predicate_trace_l (K : M.Models KPi) {x : M.Domain} (hx : Lp_d φ ρ x) :
    ∃ y, Lp_d φ ρ y ∧ ∀ t, M.mem t y ↔ M.mem t x ∧ φ.denote ρ t := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨a, Y, oa, ⟨A, hy, ha⟩, hx⟩ := hx
  obtain ⟨y, hxy⟩ := ra_cut_exists_l h A x
  have hyY := (ja_value_closed_l K oa hy).2 x hx y hxy
  exact ⟨y, ⟨a, Y, oa, ⟨A, hy, ha⟩, hyY⟩, fun t => ((ra_cut_iff_l.mp hxy) t).trans
    (and_congr_right fun ht => ha t (ja_value_trans_l K hy x hx t ht))⟩

end YesMetaZFC.SetTheory.InnerModel
