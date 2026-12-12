import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.Card.Basic

/-! # 相对 Jensen 层的可接受性

新出现的序数子集使相应一步中已有的集合得到一个小编号。由这个局部条件
推出幂集的层界，并证明稳定层取并保留可接受性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_accept_step_d / ra_accept_step_m (X Y) in M using (kp_pair_l k), k, k.1 :=
  ⟪∀ κ ∈ Y, KP.ord0_sat_l(κ) → (∃ C ∈ Y, C ∉ X ∧ C ⊆ κ) →
    ∃ f ∈ Y, Formula.satisfies_isInjectionFromTo_iff(f, X, κ)⟫

variable (k : M.Models KP) in
set_predicate Ra_acceptable_d / ra_acceptable_m (P a) in M using k, k.1, (kp_pair_l k) :=
  ⟪∀ β ∈ a, ∀ X Y, Ja_value_d(P, β, X) → ja_step_sat_l(P, X, Y) → Ra_accept_step_d(X, Y)⟫

/-- 可接受性只依赖最高层载体上的谓词迹。 -/
theorem Ra_acceptable_d.congr_l (Z : M.Models ZF) {A B a C : M.Domain}
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (h : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x B)) : Ra_acceptable_d (ZF.modelsKP Z) B a := by
  let K := ZF.models_kpi_l Z
  have hC' := ja_value_congr_l K oa hC same
  intro β hb X Y hX hY
  have xC := ja_value_mono_l K (oa.transitive β hb) hX hC'
  have yC y (hy : M.mem y Y) := (ja_value_equation_l K hC' y).mpr ⟨β,hb,X,hX,Y,hY,hy⟩
  have tr := ja_step_trans_l K (ja_value_trans_l K hX) hY
  have hX' := ja_value_congr_l K (oa.mem hb) hX (fun x hx => (same x (xC x hx)).symm)
  have hY' := ja_step_congr_l K hY (fun x hx z hz => (same z (yC z (tr x hx z hz))).symm)
  balance [h]

variable (k : M.Models KP) in
private set_predicate Ra_birth_d / ra_birth_m (P C β) in M using k :=
  ⟪∃ X Y, Ja_value_d(P, β, X) ∧ ja_step_sat_l(P, X, Y) ∧ C ∈ Y⟫

variable (e : Extensional M) in
private set_predicate Ra_pair_box_d / ra_pair_box_m (x D E) in M using e :=
  ⟪∃ s ∈ D, ∃ t ∈ E, kpair0_sat_l(x, s, t)⟫

/-- 在原层内把实际单射限制到属于该层的较小定义域。 -/
theorem ja_restrict_injection_l (Z : M.Models ZF) {P a X f D E B : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d P a X) (hf : M.mem f X) (hb : M.mem B X) (he : M.mem E X)
    (fn : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D E) (sub : M.MemberSubset B D) :
    ∃ g, M.mem g X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g B E := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_pair_box_m .newest (.bound 1) (.bound 2)
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => E), fun _ => E⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Ra_pair_box_d p B E := by
    simp only [φ, schema_read, ra_pair_box_sat_l Z.1]; rfl
  obtain_dep ⟨g, hg, read⟩ := ja_separation_l Z oa h hf φ ρ (Fin.cases hb (fun _ => he))
  have entry s t : Rd_entry_d s t g ↔ M.mem s B ∧ M.mem t E ∧ Rd_entry_d s t f := by
    constructor
    · rintro ⟨p, tag, pg⟩
      have ⟨pf, box⟩ := (read p).mp pg
      obtain_dep ⟨s', hs, t', ht, code⟩ := (sat p).mp box
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag code
      exact ⟨hs, ht, p, tag, pf⟩
    · rintro ⟨hs, ht, p, tag, pf⟩
      exact ⟨p, tag, (read p).mpr ⟨pf, (sat p).mpr ⟨s, hs, t, ht, tag⟩⟩⟩
  have total s (hs : M.mem s B) : ∃ t, M.mem t E ∧ Rd_entry_d s t g := by
    obtain_dep ⟨t, ht, st⟩ := fn.1.2.2 s (sub s hs)
    exact ⟨t, ht, (entry s t).mpr ⟨hs, ht, st⟩⟩
  have rel : M.IsSetRelation I g := fun p hp => fn.1.1.1 p ((read p).mp hp).1
  have function : M.IsSetFunction I g :=
    ⟨rel, fun s t u st su => fn.1.1.2 s t u ((entry s t).mp st).2.2 ((entry s u).mp su).2.2⟩
  exact ⟨g, hg, ⟨function, (fun s => ⟨fun hs => (total s hs).imp fun _ h => h.2,
    fun ⟨t, st⟩ => ((entry s t).mp st).1⟩), total⟩,
    fun s t u su tu => fn.2 s t u ((entry s u).mp su).2.2 ((entry t u).mp tu).2.2⟩

/-- 在可接受层中，κ 的子集在第一个已容纳大定义域的层内出现。 -/
theorem ra_acceptable_initial_subset_l (Z : M.Models ZF) {P a X κ τ T B C : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d P a X) (acc : Ra_acceptable_d (ZF.modelsKP Z) P a)
    (ta : M.mem τ a) (ht : Ja_value_d P τ T) (oκ : M.IsOrdinal κ) (kt : M.mem κ T)
    (bX : M.mem B X) (bT : M.MemberSubset B T)
    (large : ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f B κ)
    (hx : M.mem C X) (sub : M.MemberSubset C κ) : M.mem C T := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let φ : UnarySchema 2 := {code := closedₛ ra_birth_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 2 := ⟨fun i => [P, C].get i, fun _ => a⟩
  have sat β : φ.denote ρ β ↔ Ra_birth_d P C β := by
    simp only [φ, schema_eval, ra_birth_sat_l k]; rfl
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ ρ a
  have read β : M.mem β D ↔ M.mem β a ∧ Ra_birth_d P C β := (hd β).trans (and_congr_right fun _ => sat β)
  obtain_dep ⟨β₀, ba, U, hu, V, hv, cv⟩ := (ja_value_equation_l K h C).mp hx
  obtain_dep ⟨β, bd, least⟩ := KP.mem_minimal_exists_d k ⟨β₀, (read β₀).mpr ⟨ba, U, V, hu, hv, cv⟩⟩
  obtain_dep ⟨hβ, U, V, hu, hv, cV⟩ := (read β).mp bd
  have new : ¬ M.mem C U := by
    intro cU
    obtain_dep ⟨γ, gb, X', hX', Y', hY', cy⟩ := (ja_value_equation_l K hu C).mp cU
    exact least γ ((read γ).mpr ⟨oa.transitive β hβ γ gb, X', Y', hX', hY', cy⟩) gb
  have impossible (le : M.MemberSubset τ β) : False := by
    have tu := ja_value_mono_l K le ht hu
    have κU := tu κ kt
    have κV := (ja_step_spec_l K hv).2.1 κ κU
    obtain_dep ⟨f, hfv, inj⟩ := acc β hβ U V hu hv κ κV oκ ⟨C, cV, new, sub⟩
    have hfx := (ja_value_equation_l K h f).mpr ⟨β, hβ, U, hu, V, hv, hfv⟩
    have κX := ja_value_mono_l K (oa.transitive τ ta) ht h κ kt
    obtain_dep ⟨f', fX, fi⟩ := ja_restrict_injection_l Z oa h hfx bX κX inj fun x hx => tu x (bT x hx)
    exact large f' fX fi
  rcases oa.compare_eq_l Z.1 hβ ta with rfl | bt | tb
  · exact (impossible (fun _ h => h)).elim
  · exact (ja_value_equation_l K ht C).mpr ⟨β, bt, U, hu, V, hv, cV⟩
  · exact (impossible ((oa.mem hβ).transitive τ tb)).elim

/-- 在可接受层中，所有 κ 的子集在下一个不能单射进 κ 的序数层之前出现。 -/
theorem ra_acceptable_subset_l (Z : M.Models ZF) {P a X κ τ T C : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d P a X) (acc : Ra_acceptable_d (ZF.modelsKP Z) P a)
    (ta : M.mem τ a) (kt : M.mem κ τ) (ht : Ja_value_d P τ T)
    (large : ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f τ κ)
    (hx : M.mem C X) (sub : M.MemberSubset C κ) : M.mem C T := by
  let K := ZF.models_kpi_l Z
  have ot := oa.mem ta
  balance [ra_acceptable_initial_subset_l, ot.mem, ja_value_ordinals_l]

/-- 可接受层的内部幂集可由下层实际分离出来。 -/
theorem ra_acceptable_power_l (Z : M.Models ZF) {P a X κ τ : M.Domain}
    (oa : M.IsOrdinal a) (h : Ja_value_d P a X) (acc : Ra_acceptable_d (ZF.modelsKP Z) P a)
    (ta : M.mem τ a) (kt : M.mem κ τ)
    (large : ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f τ κ) :
    ∃ B, M.mem B X ∧ ∀ C, M.mem C B ↔ M.mem C X ∧ M.MemberSubset C κ := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨T, ht⟩ := ja_value_exists_l K P τ
  have tx := ja_value_mem_l K ta ht h
  have κX := ja_value_ordinals_l K oa h κ (oa.transitive τ ta κ kt)
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := by rw [Definitional.ClosedFormula.erase_of_open]; exact .atom .. }
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  have sat C : φ.toUnarySchema.denote ρ C ↔ M.MemberSubset C κ := by
    simp only [φ, schema_read, Formula.satisfies_subset_iff]; rfl
  obtain_dep ⟨B, bx, read⟩ := ja_separation_l Z oa h tx φ ρ (fun _ => κX)
  refine ⟨B, bx, fun C => (read C).trans ((and_congr_right fun _ => sat C).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨ct, sub⟩
    exact ⟨ja_value_mono_l K (oa.transitive τ ta) ht h C ct, sub⟩
  · rintro ⟨cx, sub⟩
    exact ⟨ra_acceptable_subset_l Z oa h acc ta kt ht large cx sub, sub⟩

/-- 稳定极限处的每个宏后继都可以回读到同一个已有的可接受阶段。 -/
theorem Ra_liminf_d.acceptable_l (Z : M.Models ZF) {θ F δ Y P : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) (lim : M.IsLimitOrdinal δ)
    (rows : ∀ i, M.mem i θ → ∀ p (v : Fin 3 → M.Domain), Rd_entry_d i p F → Rt_tuple_d v p →
      Ra_acceptable_d (ZF.modelsKP Z) (v 2) (v 0)) :
    Ra_acceptable_d (ZF.modelsKP Z) P δ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  intro β hb X V hx hv
  obtain_dep ⟨γ, hg, bg⟩ := lim.2.2 β hb
  obtain_dep ⟨C, hc⟩ := ja_value_exists_l K P γ
  obtain_dep ⟨A, ha⟩ := ra_cut_exists_l k P C
  obtain_dep ⟨i, hi, tail⟩ := (h.2.2.1 γ C A).mpr ⟨hg, hc, ha⟩
  obtain_dep ⟨p, v, ip, code, o, bound, _, _, cut⟩ := tail i hi (.inl rfl)
  have xc := ja_value_mono_l K ((lim.1.mem hg).transitive β bg) hx hc
  have vc t (ht : M.mem t V) := (ja_value_equation_l K hc t).mpr ⟨β, bg, X, hx, V, hv, ht⟩
  have same t (ht : M.mem t C) : M.mem t P ↔ M.mem t (v 2) :=
    (((ra_cut_iff_l.mp ha) t).trans (and_iff_right ht)).symm.trans
      (((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht))
  have hx' := ja_value_congr_l K (lim.1.mem hb) hx (fun t ht => same t (xc t ht))
  have tr := ja_step_trans_l K (ja_value_trans_l K hx) hv
  have hv' := ja_step_congr_l K hv (fun x hx t ht => same t (vc t (tr x hx t ht)))
  exact rows i hi p v ip code β (o.transitive γ bound β bg) X V hx' hv'

end YesMetaZFC.SetTheory.InnerModel
