import YesMetaZFC.SetTheory.Topology.FiniteSequenceCriterion
import YesMetaZFC.SetTheory.DependentChoice

/-! # 从稠密点列聚点得到连续像有界

目标空间由一列递增闭集穷尽，且每点属于某一项的内部。对实数线，
闭区间 [−n,n] 给出所需的穷尽；这里证明不依赖数域运算的拓扑部分。
-/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tp_exhaust_d / tp_exhaust_m (Y σ B) in M using I :=
  ⟪(∀ i S, Formula.satisfies_orderedPairMem_iff(i, S, B) → Tp_closed_d(Y, σ, S)) ∧
    (∀ i j S T, Formula.satisfies_orderedPairMem_iff(i, S, B) →
      Formula.satisfies_orderedPairMem_iff(j, T, B) → i ∈ j → S ⊆ T) ∧
    ∀ y ∈ Y, ∃ i S V, Formula.satisfies_orderedPairMem_iff(i, S, B) ∧ V ∈ σ ∧ y ∈ V ∧ V ⊆ S⟫

private set_predicate Tp_escape_d / tp_escape_m (f B n x) in M using I :=
  ⟪∃ S y, Formula.satisfies_orderedPairMem_iff(n, S, B) ∧
    Formula.satisfies_orderedPairMem_iff(x, y, f) ∧ ¬ y ∈ S⟫

/-- 稠密子集上的每个内部 ω 列若有聚点，连续像就包含于目标穷尽的某一项。 -/
theorem tp_bounded_image_l (Z : M.Models ZFC) {ω X τ D Y σ P B f}
    (dense : ∀ U, M.mem U τ → (∃ x, M.mem x U) → ∃ x, M.mem x D ∧ M.mem x U)
    (compact : ∀ C, M.IsSetFunctionFromTo I C ω D → ∃ x, M.mem x X ∧ Tp_acc_d I ω τ C x)
    (hB : M.IsSetFunctionFromTo I B ω P) (exhaust : Tp_exhaust_d I Y σ B) (hf : Tp_cont_d I X Y τ σ f) :
    ∃ n S, M.PairMember I n S B ∧ ∀ x y, M.PairMember I x y f → M.mem y S := by
  let z := ZFC.models_zf_l Z
  apply Classical.byContradiction
  intro hn
  let φ : BinarySchema 2 := {code := closedₛ (tp_escape_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push B
  have read n x : φ.denote ρ n x ↔ Tp_escape_d I f B n x := readₛ tp_escape_sat_l I _ _ _ _ _
  obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := D) (by
    intro n hnω
    obtain ⟨S, _, hS⟩ := hB.2.2 n hnω
    obtain ⟨x, y, hxy, hy⟩ : ∃ x y, M.PairMember I x y f ∧ ¬ M.mem y S :=
      Classical.byContradiction (fun h => hn ⟨n, S, hS, fun x y hxy =>
        Classical.byContradiction (fun hy => h ⟨x, y, hxy, hy⟩)⟩)
    obtain ⟨V, hv, hV⟩ := (exhaust.1 n S hS).2
    obtain ⟨U, hu, hU⟩ := hf.2 V hv
    obtain ⟨a, ha, hau⟩ := dense U hu ⟨x, (hU x).mpr
      ⟨y, (hV y).mpr ⟨hf.1.output_mem_of_pairMember hxy, hy⟩, hxy⟩⟩
    obtain ⟨b, hb, hab⟩ := (hU a).mp hau
    exact ⟨a, ha, (read n a).mpr ⟨S, b, hS, hab, ((hV b).mp hb).2⟩⟩)
  obtain ⟨x, hx, hacc⟩ := compact C hC
  obtain ⟨y, hy, hxy⟩ := hf.1.2.2 x hx
  obtain ⟨k, S, V, hS, hv, hyV, hvS⟩ := exhaust.2.2 y hy
  obtain ⟨U, hu, hU⟩ := hf.2 V hv
  obtain ⟨n, _, hkn, a, ha, hna⟩ := hacc U hu ((hU x).mpr ⟨y, hyV, hxy⟩) k (hB.input_mem_of_pairMember hS)
  obtain ⟨T, b, hT, hab, hbT⟩ := (read n a).mp (hc n a hna)
  obtain ⟨c, hc, hac⟩ := (hU a).mp ha
  exact hbT (hf.1.1.2 a c b hac hab ▸ (exhaust.2.1 k n S T hS hT hkn c (hvS c hc)))

set_predicate Vt_finite_nat_d / vt_finite_nat_m (ω F) in M using I :=
  ⟪F ⊆ ω ∧ finite_sat_l(ω, F) ∧ ∃ x ∈ F, x ∈ F⟫

/-- 论文用到的充分方向中，块列聚点条件推出连续像的闭穷尽界。 -/
theorem psi_vt_bounded_image_l (Z : M.Models ZFC) {ω A X τ H σ P Y υ Q B f} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U) (hP : M.IsPowerSetOf P ω)
    (blocks : ∀ C, Bl_seq_d I ω P C → ∃ L, M.mem L H ∧ Tp_acc_d I ω σ C L)
    (hB : M.IsSetFunctionFromTo I B ω Q) (exhaust : Tp_exhaust_d I Y υ B) (hf : Tp_cont_d I H Y σ υ f) :
    ∃ n S, M.PairMember I n S B ∧ ∀ x y, M.PairMember I x y f → M.mem y S := by
  let z := ZFC.models_zf_l Z
  let φ : UnarySchema 1 := {code := closedₛ (vt_finite_nat_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain ⟨D, hD⟩ := ZF.separation_exists_d z φ ρ H
  have d F : M.mem F D ↔ M.mem F H ∧ Vt_finite_nat_d I ω F :=
    (hD F).trans (and_congr_right fun _ => by exact readₛ vt_finite_nat_sat_l I Z.1 _ _ _)
  exact tp_bounded_image_l I Z (fun U hu hn => by
    obtain ⟨F, hFU, hFn, hFf, hFne⟩ := psi_vt_dense_l I z hω hA hΨ hτ hH hσ hu hn
    obtain ⟨x, hx⟩ := hFne
    exact ⟨F, (d F).mpr ⟨((hσ U).mp hu).1 F hFU, hFn, hFf, x, hx, hx⟩, hFU⟩)
    (fun C hC => psi_finite_seq_acc_l I Z hω hA hΨ hτ hH hσ hP hC (fun i F h =>
      let f := ((d F).mp (hC.output_mem_of_pairMember h)).2
      ⟨f.1, f.2.1, f.2.2.imp (fun _ h => h.1)⟩) blocks) hB exhaust hf

end YesMetaZFC.SetTheory.Topology
