import YesMetaZFC.SetTheory.Topology.Psi
import YesMetaZFC.SetTheory.Topology.Vietoris
import YesMetaZFC.SetTheory.Combinatorics.BlockSequence
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # Ψ 超空间中有限块列的聚点

上方条件合并成一个几乎包含候选族所有成员的自然数集；下方条件由
有限个族点的迹读取。抽取开放邻域中的族点和有限误差只需内部有限归纳。
-/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Psi_trace_acc_d / psi_trace_acc_m (ω C L) in M using I :=
  ⟪∀ G, finite_sat_l(ω, G) → G ⊆ L → ∀ Y, Y ⊆ ω → (∀ a ∈ L, Fe_subset_d(ω, a, Y)) →
    ∀ k ∈ ω, ∃ i ∈ ω, k ∈ i ∧ ∃ B, Formula.satisfies_orderedPairMem_iff(i, B, C) ∧
      B ⊆ Y ∧ ∀ a ∈ G, ∃ x ∈ B, x ∈ a⟫

private set_predicate Psi_refine_d / psi_refine_m (ω τ L G) in M using I :=
  ⟪(∀ V ∈ G, V ∈ τ ∧ ∃ a ∈ L, a ∈ V) → ∃ S E,
    finite_sat_l(ω, S) ∧ S ⊆ L ∧ finite_sat_l(ω, E) ∧
      ∀ V ∈ G, ∃ a ∈ S, a ∈ V ∧ (∀ x ∈ a, ¬ x ∈ E → x ∈ V)⟫

private set_predicate Psi_collar_d / psi_collar_m (a V) in M :=
  ⟪∀ x, x ∈ V ↔ Formula.satisfies_extensionalEq_iff_eq(x, a) ∨ x ∈ a⟫

private theorem psi_finite_refine_l (Z : M.Models ZF) {ω A X τ L G} (hω : M.IsOmega ω)
    (hΨ : Psi_space_d I ω A X τ) (hL : M.MemberSubset L A) (hg : Finite_d I ω G) :
    Psi_refine_d I ω τ L G := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 3 := {code := closedₛ (psi_refine_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push τ).push L
  have read G : φ.denote ρ G ↔ Psi_refine_d I ω τ L G := readₛ psi_refine_sat_l I Z.1 _ _ _ _ _
  apply (read G).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ G hg)
  · intro O ho
    have hf := ZF.finite_empty_l I Z hω ho
    exact (read O).mpr (fun _ => ⟨O, O, hf, fun x hx => (ho x hx).elim, hf, fun x hx => (ho x hx).elim⟩)
  · intro B V D _ ih hD
    apply (read D).mpr
    intro h
    obtain ⟨S, E, hs, hSL, he, hold⟩ := (read B).mp ih (fun V hV => h V ((hD V).mpr (Or.inl hV)))
    obtain ⟨hV, a, ha, haV⟩ := h V ((hD V).mpr (Or.inr rfl))
    obtain ⟨D', hd, h⟩ := ((hΨ.2 V).mp hV).2 a (hL a ha) haV
    obtain ⟨S', hS'⟩ := KP.exists_insert K S a
    obtain ⟨E', hE'⟩ := KP.exists_unionOfTwo K E D'
    refine ⟨S', E', ZF.finite_insert_l I Z hω hs hS', fun x hx => ((hS' x).mp hx).elim (hSL x) (fun e => e.symm ▸ ha),
      ZF.finite_union_l I Z hω he hd hE', fun U hU => ?_⟩
    rcases (hD U).mp hU with hU | rfl
    · obtain ⟨b, hb, hbU, hu⟩ := hold U hU
      exact ⟨b, (hS' b).mpr (Or.inl hb), hbU, fun x hx h => hu x hx (fun he => h ((hE' x).mpr (Or.inl he)))⟩
    · exact ⟨a, (hS' a).mpr (Or.inr rfl), haV, fun x hx hx' =>
        (h x hx).resolve_right (fun hd => hx' ((hE' x).mpr (Or.inr hd)))⟩

theorem psi_block_mem_l (Z : M.Models ZF) {ω A X τ H P C} (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hH : Vt_space_d X τ H) (hC : Bl_seq_d I ω P C) :
    ∀ i B, M.PairMember I i B C → M.mem B H := by
  intro i B hB
  obtain ⟨h, hf, hne⟩ := hC.2.1 i B hB
  exact (hH B).mpr ⟨psi_closed_finite_l I Z hA hΨ h hf, hne⟩

/-- 论文引理 2.1 的合并上方条件形式。 -/
theorem psi_trace_acc_iff_l (Z : M.Models ZF) {ω A X τ H σ P C L} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hH : Vt_space_d X τ H)
    (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U) (hC : Bl_seq_d I ω P C)
    (hL : M.MemberSubset L A) (hne : ∃ a, M.mem a L) : Tp_acc_d I ω σ C L ↔ Psi_trace_acc_d I ω C L := by
  let K := ZF.modelsKP Z
  have hLH := (hH L).mpr ⟨psi_closed_ad_l I Z hω hA hΨ hL, hne.imp (fun _ h => ⟨h, h⟩)⟩
  rw [vt_acc_iff_basic_l I Z hσ (psi_block_mem_l I Z hA hΨ hH hC) hLH]
  constructor
  · intro h G hg hG Y hY hy k hk
    obtain ⟨O, hO⟩ := KP.exists_unionOfTwo K L Y
    have ho := psi_mix_open_l I Z hA hΨ hL hY hO hy
    let φ : BinarySchema 0 := {code := closedₛ psi_collar_m (.bound 1) .newest}
    let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
    have read a V : φ.denote ρ a V ↔ Psi_collar_d a V := readₛ psi_collar_sat_l Z.1 _ _ _
    have tot a (ha : M.mem a G) : ∃ V, φ.denote ρ a V := by
      obtain ⟨V, _, _, h⟩ := psi_ad_clopen_l I Z hω hA hΨ (hL a (hG a ha))
      exact ⟨V, (read a V).mpr h⟩
    have unique a (_ : M.mem a G) V W (h : φ.denote ρ a V) (g : φ.denote ρ a W) : V = W :=
      Z.1.eq_of_same_members V W (fun x => (((read a V).mp h) x).trans (((read a W).mp g) x).symm)
    obtain ⟨D, hD⟩ := ZF.exists_functionalImageOn Z φ ρ G tot unique
    have hd := ZF.finite_defined_image_l I Z hω hg φ ρ tot unique hD
    have openV a V (ha : M.mem a G) (hv : φ.denote ρ a V) : M.mem V τ := by
      obtain ⟨W, hw, _, h⟩ := psi_ad_clopen_l I Z hω hA hΨ (hL a (hG a ha))
      exact (unique a ha W V ((read a W).mpr h) hv) ▸ hw
    have hDτ : M.MemberSubset D τ := fun V hv => ((hD V).mp hv).elim (fun a ha => openV a V ha.1 ha.2)
    have basic : Vt_test_d O D L := ⟨fun x hx => (hO x).mpr (Or.inl hx), fun V hv => by
      obtain ⟨a, ha, hp⟩ := (hD V).mp hv
      exact ⟨a, hG a ha, ((read a V).mp hp a).mpr (Or.inl rfl)⟩⟩
    obtain ⟨i, hi, hk', B, hiB, hb⟩ := h O ho D hd hDτ basic k hk
    have hn := (hC.2.1 i B hiB).1
    refine ⟨i, hi, hk', B, hiB, fun x hx => ((hO x).mp (hb.1 x hx)).resolve_left
      (fun h => psi_ad_not_nat_l I Z hA (hL x h) (hn x hx)), fun a ha => ?_⟩
    obtain ⟨V, hv⟩ := tot a ha
    obtain ⟨x, hx, hxV⟩ := hb.2 V ((hD V).mpr ⟨a, ha, hv⟩)
    exact ⟨x, hx, (((read a V).mp hv x).mp hxV).resolve_left
      (fun e => psi_ad_not_nat_l I Z hA (hL a (hG a ha)) (e ▸ hn x hx))⟩
  · intro h O ho G hg hG htest k hk
    obtain ⟨S, E, hS, hSL, hE, ref⟩ := psi_finite_refine_l I Z hω hΨ hL hg
      (fun U hu => ⟨hG U hu, htest.2 U hu⟩)
    obtain ⟨Y, hY⟩ := KP.intersection_exists_d K O ω
    have hy a (ha : M.mem a L) : Fe_subset_d I ω a Y := by
      obtain ⟨F, hF, hf⟩ := ((hΨ.2 O).mp ho).2 a (hL a ha) (htest.1 a ha)
      exact ⟨F, hF, fun x hx => (hf x hx).imp_left
        (fun hxO => (hY x).mpr ⟨hxO, (hA.1 a (hL a ha)).1 x hx⟩)⟩
    obtain ⟨j, hj, hjavoid⟩ := bl_finite_avoid_l I Z hω hC hE
    let o := hω.isOrdinal K
    obtain ⟨q, hq, hkq, hjq⟩ : ∃ q, M.mem q ω ∧ (k = q ∨ M.mem k q) ∧ (j = q ∨ M.mem j q) := by
      rcases o.compare_eq_l Z.1 hk hj with e | e | e
      · exact ⟨j, hj, Or.inl e, Or.inl rfl⟩
      · exact ⟨j, hj, Or.inr e, Or.inl rfl⟩
      · exact ⟨k, hk, Or.inl rfl, Or.inr e⟩
    obtain ⟨i, hi, hqi, B, hiB, hBY, hhit⟩ := h S hS hSL Y
      (fun x hx => ((hY x).mp hx).2) hy q hq
    have hki := hkq.elim (fun e => e.symm ▸ hqi) (fun h => (o.mem hi).transitive q hqi k h)
    have hji := hjq.elim (fun e => e.symm ▸ hqi) (fun h => (o.mem hi).transitive q hqi j h)
    have avoid := hjavoid i hi (fun h => o.wellOrder.linear.irrefl i hi ((o.mem hi).transitive j hji i h))
    refine ⟨i, hi, hki, B, hiB, ⟨fun x hx => ((hY x).mp (hBY x hx)).1, fun U hu => ?_⟩⟩
    obtain ⟨a, ha, _, hnear⟩ := ref U hu
    obtain ⟨x, hx, hxa⟩ := hhit a ha
    exact ⟨x, hx, hnear x hxa (fun he => avoid ⟨B, hiB, x, hx, he⟩)⟩

end YesMetaZFC.SetTheory.Topology
