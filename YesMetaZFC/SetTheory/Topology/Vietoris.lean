import YesMetaZFC.SetTheory.Topology.Basic
import YesMetaZFC.SetTheory.Card.Finite

/-! # 非空闭集上的内部 Vietoris 拓扑

一个基本邻域给出一个上方包含条件，以及内部有限多个下方相交条件。
此表示直接保留上、下 Vietoris 子基。两组条件的交仍用一个上方开集和有限下方族表示。
-/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Vt_space_d / vt_space_m (X τ H) in M :=
  ⟪∀ F, F ∈ H ↔ Tp_closed_d(X, τ, F) ∧ ∃ x ∈ F, x ∈ F⟫

set_predicate Vt_test_d / vt_test_m (O G F) in M :=
  ⟪F ⊆ O ∧ ∀ V ∈ G, ∃ x ∈ F, x ∈ V⟫

set_predicate Vt_open_d / vt_open_m (ω H τ U) in M using I :=
  ⟪U ⊆ H ∧ ∀ F ∈ U, ∃ O ∈ τ, ∃ G, finite_sat_l(ω, G) ∧ G ⊆ τ ∧ Vt_test_d(O, G, F) ∧
    ∀ K ∈ H, Vt_test_d(O, G, K) → K ∈ U⟫

set_predicate Vt_basic_acc_d / vt_basic_acc_m (ω τ C F) in M using I :=
  ⟪∀ O ∈ τ, ∀ G, finite_sat_l(ω, G) → G ⊆ τ → Vt_test_d(O, G, F) →
    ∀ k ∈ ω, ∃ i ∈ ω, k ∈ i ∧ ∃ A, Formula.satisfies_orderedPairMem_iff(i, A, C) ∧ Vt_test_d(O, G, A)⟫

theorem vt_space_l (Z : M.Models ZF) (X τ : M.Domain) : ∃ H, Vt_space_d X τ H := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z X
  let φ : UnarySchema 2 := {code := closedₛ (.conj (tp_closed_m (.bound 2) (.bound 1) .newest)
    (.existsE (.mem .newest (.bound 1))))}
  let ρ := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push τ
  obtain ⟨H, hH⟩ := ZF.separation_exists_d Z φ ρ P
  refine ⟨H, fun F => (hH F).trans ?_⟩
  have r : φ.denote ρ F ↔ Tp_closed_d X τ F ∧ ∃ x, M.mem x F := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, tp_closed_sat_l,
      Formula.satisfies_exists_iff, Formula.satisfies_mem_iff]
    rfl
  exact ⟨fun h => (r.mp h.2).imp_right (fun h => h.imp (fun _ h => ⟨h, h⟩)),
    fun ⟨h, x, hx, _⟩ => ⟨(hP F).mpr h.1, r.mpr ⟨h, x, hx⟩⟩⟩

/-- 上方开集与有限下方开集族给出一个实际的 Vietoris 开邻域。 -/
theorem vt_basic_l (Z : M.Models ZF) {ω H τ O G} (ho : M.mem O τ)
    (hf : Finite_d I ω G) (hG : M.MemberSubset G τ) :
    ∃ U, Vt_open_d I ω H τ U ∧ ∀ F, M.mem F U ↔ M.mem F H ∧ Vt_test_d O G F := by
  let φ : UnarySchema 2 := {code := closedₛ vt_test_m (.bound 2) (.bound 1) .newest}
  let ρ := (⟨fun _ => O, fun _ => O⟩ : Env M 1).push G
  obtain ⟨U, hU⟩ := ZF.separation_exists_d Z φ ρ H
  have read F : M.mem F U ↔ M.mem F H ∧ Vt_test_d O G F :=
    (hU F).trans (and_congr_right fun _ => by exact readₛ vt_test_sat_l _ _ _ _)
  exact ⟨U, ⟨fun F h => ((read F).mp h).1, fun F h =>
    ⟨O, ho, G, hf, hG, ((read F).mp h).2, fun K hK h => (read K).mpr ⟨hK, h⟩⟩⟩, read⟩

theorem vt_topology_l (Z : M.Models ZF) {ω X τ H} (hω : M.IsOmega ω)
    (hτ : Top_d X τ) (hH : Vt_space_d X τ H) :
    ∃ σ, Top_d H σ ∧ ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U := by
  let K := ZF.modelsKP Z
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z H
  let φ : UnarySchema 3 := {code := closedₛ (vt_open_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push H).push τ
  obtain ⟨σ, hσ⟩ := ZF.separation_exists_d Z φ ρ P
  have read U : M.mem U σ ↔ Vt_open_d I ω H τ U := by
    have r : φ.denote ρ U ↔ Vt_open_d I ω H τ U := readₛ vt_open_sat_l I Z.1 _ _ _ _ _
    exact (hσ U).trans ⟨fun h => r.mp h.2, fun h => ⟨(hP U).mpr h.1, r.mpr h⟩⟩
  obtain ⟨e, he⟩ := KP.exists_empty K
  have he' := ZF.finite_empty_l I Z hω he
  refine ⟨σ, ⟨fun U h => ((read U).mp h).1, ?_, ?_, ?_, ?_⟩, read⟩
  · exact (read H).mpr ⟨fun _ h => h, fun F h => ⟨X, hτ.2.1, e, he', fun x hx => (he x hx).elim,
      ⟨((hH F).mp h).1.1, fun x hx => (he x hx).elim⟩, fun _ h _ => h⟩⟩
  · exact ⟨e, he, (read e).mpr ⟨fun x hx => (he x hx).elim, fun x hx => (he x hx).elim⟩⟩
  · intro U V hu hv
    obtain ⟨W, hW⟩ := KP.intersection_exists_d K U V
    obtain ⟨hU, hu⟩ := (read U).mp hu
    obtain ⟨_, hv⟩ := (read V).mp hv
    refine ⟨W, hW, (read W).mpr ⟨fun x hx => hU x ((hW x).mp hx).1, fun F hf => ?_⟩⟩
    obtain ⟨O, ho, G, g, hg, hF, h⟩ := hu F ((hW F).mp hf).1
    obtain ⟨O', ho', G', g', hg', hF', h'⟩ := hv F ((hW F).mp hf).2
    obtain ⟨O₀, hO₀, ho₀⟩ := hτ.2.2.2.1 O O' ho ho'
    obtain ⟨G₀, hG₀⟩ := KP.exists_unionOfTwo K G G'
    refine ⟨O₀, ho₀, G₀, ZF.finite_union_l I Z hω g g' hG₀,
      fun U h => ((hG₀ U).mp h).elim (hg U) (hg' U),
      ⟨fun x hx => (hO₀ x).mpr ⟨hF.1 x hx, hF'.1 x hx⟩,
        fun U h => ((hG₀ U).mp h).elim (hF.2 U) (hF'.2 U)⟩, fun M hM hM' => (hW M).mpr ?_⟩
    exact ⟨h M hM ⟨fun x hx => ((hO₀ x).mp (hM'.1 x hx)).1,
      fun U hu => hM'.2 U ((hG₀ U).mpr (Or.inl hu))⟩,
      h' M hM ⟨fun x hx => ((hO₀ x).mp (hM'.1 x hx)).2, fun U hu => hM'.2 U ((hG₀ U).mpr (Or.inr hu))⟩⟩
  · intro A hA
    obtain ⟨U, hU⟩ := KP.exists_union K A
    refine ⟨U, hU, (read U).mpr ⟨fun F h => ((hU F).mp h).elim (fun V h => ((read V).mp (hA V h.1)).1 F h.2),
      fun F h => ?_⟩⟩
    obtain ⟨V, hV, hF⟩ := (hU F).mp h
    obtain ⟨O, ho, G, hG, hg, htest, h⟩ := ((read V).mp (hA V hV)).2 F hF
    exact ⟨O, ho, G, hG, hg, htest, fun K hK ht => (hU K).mpr ⟨V, hV, h K hK ht⟩⟩

/-- 检验块序列的聚点，只需检验所有基本邻域中命中的指标无界。 -/
theorem vt_acc_iff_basic_l (Z : M.Models ZF) {ω H τ σ C F}
    (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hC : ∀ i A, M.PairMember I i A C → M.mem A H) (hF : M.mem F H) :
    Tp_acc_d I ω σ C F ↔ Vt_basic_acc_d I ω τ C F := by
  constructor
  · intro h O ho G hg hG htest k hk
    obtain ⟨U, hu, hU⟩ := vt_basic_l I Z ho hg hG
    obtain ⟨n, hn, hk', A, ha, hna⟩ := h U ((hσ U).mpr hu) ((hU F).mpr ⟨hF, htest⟩) k hk
    exact ⟨n, hn, hk', A, hna, ((hU A).mp ha).2⟩
  · intro h U hu hf k hk
    obtain ⟨O, ho, G, hg, hG, htest, hU⟩ := ((hσ U).mp hu).2 F hf
    obtain ⟨n, hn, hk', A, hna, ha⟩ := h O ho G hg hG htest k hk
    exact ⟨n, hn, hk', A, hU A (hC n A hna) ha, hna⟩

end YesMetaZFC.SetTheory.Topology
