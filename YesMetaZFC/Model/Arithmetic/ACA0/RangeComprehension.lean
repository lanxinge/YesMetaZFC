import YesMetaZFC.Model.Arithmetic.ACA0.RangeGraph
import YesMetaZFC.Model.Arithmetic.ACA0.RangeRelation
import YesMetaZFC.Model.Arithmetic.ACA0.Rules
import YesMetaZFC.Model.Arithmetic.RCA0.SigmaArithmetic

/-! # RCA₀ 中单射值域公理与 ACA₀ 等价

有界矩阵先由最小见证构造单射。取其值域中带零标记的元素即得原矩阵的存在投影。
任意 Σ⁰₁ 公式可化为一个存在量词与有界矩阵，再由逐层投影取得全部算术理解。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Range
open Logic FirstOrder Logic.Arithmetic.ACA0.Range Logic.Arithmetic.RCA0 Graph
open Logic.Arithmetic.Z2.Pairing (pair_m)
open YesMetaZFC.Model.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
local notation "RCA" => Logic.Arithmetic.RCA0.theory_m
local notation "ACA" => Logic.Arithmetic.ACA0.theory_m
local notation "RangeTheory" => Logic.Arithmetic.ACA0.Range.theory_m
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ}
local notation "D" => Z2.num_l L
local notation "M" => Z2.reduct_m L
local notation "Pair" => Pairing.graph_l (ℳ := M)

/-- 每个带混合参数的有界公式都在模型的集域中有截面。 -/
def BoundedSets_d (L : Structure.{0,0,0,u} τ) : Prop :=
  ∀ {Θ : SortContext τ} (φ : OpenFormula τ (N :: Θ)), Bounded_m φ → ∀ η : Env L [] Θ,
    ∃ X : Z2.set_l L, ∀ n, Z2.mem_l n X ↔ φ.satisfies (η.pushFree n)

private theorem bounded_sets_m (hR : Theory.Models L RCA) : BoundedSets_d L := by
  intro Θ φ hφ η
  have ax := (Automation.ModelClosure.forall_close_iff _).mp (hR _ (.comprehension φ φ (.bounded hφ) (.bounded hφ))) η
  exact (Z2.comprehension_sat_m φ η).mp (ax ((Formula.satisfies_forallFreeTop η (.iff φ φ)).mpr (fun _ => Iff.rfl)))

/-- 带任意混合参数的有界矩阵，其数存在投影在单射值域公理下有集表示。 -/
theorem bounded_projection_m (hI : Theory.Models L ParamInd.delta_theory_m) (hc : BoundedSets_d L)
    (rule : range_m.TrueIn L) (φ : Matrix_m Δ) (hφ : Bounded_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ i : D, Z2.mem_l i X ↔ ∃ x : D, Read_d φ η i x := by
  have hD := ISigma1.delta_reduct_m hI
  have hO := ISigma1.qf_m hD
  let P := Read_d φ η
  obtain ⟨G, hG⟩ := hc (graph_m φ) (graph_bound_m hφ) η
  have graph (t y : D) : Edge_d G t y ↔ Output_d (L := L) P t y := by
    constructor
    · rintro ⟨z, p, hp⟩
      obtain ⟨u, v, q, hq⟩ := (graph_sat_m hO φ η z).mp ((hG z).mp hp)
      obtain ⟨rfl, rfl⟩ := PA.Pairing.injective_m hD t y u v p q
      exact hq
    · intro h
      obtain ⟨z, hz⟩ := Pairing.total_m (ℳ := M) t y
      exact ⟨z, hz, (hG z).mpr ((graph_sat_m hO φ η z).mpr ⟨t, y, hz, h⟩)⟩
  obtain ⟨Y, hy⟩ := relation_range_m rule G graph (output_total_m (L := L) (P := P))
    (output_functional_m (L := L) hD) (output_injective_m (L := L) hD)
  have hit (i : D) : (∃ t : D, Hit_d (L := L) P t i) ↔ ∃ x : D, P i x := by
    constructor
    · rintro ⟨_, x, _, h⟩
      exact ⟨x, h.1⟩
    · intro h
      obtain ⟨x, hx, hm⟩ := Internal.minimum_m hI φ hφ (η.pushFree i) h
      obtain ⟨t, ht⟩ := Pairing.total_m (ℳ := M) i x
      exact ⟨t, x, ht, hx, hm⟩
  let i : OpenTerm τ [N,S] N := .fvar .here
  let pull : OpenFormula τ [N,S] := Logic.Arithmetic.Z2.mem_m (Logic.Arithmetic.Z2.mul_m i i) (.fvar (.there .here))
  obtain ⟨X, hx⟩ := hc pull (.mem _ _) (Env.empty.pushFree Y)
  refine ⟨X, fun i => (hx i).trans ?_⟩
  exact (hy _).trans ((zero_tag_m hD (zero_square_m hO i)).trans (hit i))

theorem positive_set_m (hR : Theory.Models L RCA) (rule : range_m.TrueIn L)
    (φ : OpenFormula τ (N :: Δ)) (hφ : Positive_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ i : D, Z2.mem_l i X ↔ φ.satisfies (η.pushFree i) := by
  have hI : Theory.Models L ParamInd.theory_m := fun θ hθ => hR θ (ParamInd.rca_extends_m hθ)
  obtain ⟨ψ, hp, ep⟩ := exists_bounded_m.{u} hφ
  have hD : Theory.Models L ParamInd.delta_theory_m := fun θ hθ => hI θ (ParamInd.extends_delta_m hθ)
  obtain ⟨X, hx⟩ := bounded_projection_m hD (bounded_sets_m hR) rule ψ hp η
  exact ⟨X, fun i => (hx i).trans (ep L hI (η.pushFree i))⟩

theorem sigma_models_m (h : Theory.Models L RangeTheory) : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m := by
  obtain ⟨rule, hR⟩ := Theory.models_insert.mp h
  intro θ hθ
  cases hθ with
  | base hθ => exact hR _ hθ
  | collect φ hφ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    exact (Z2.comprehension_sat_m φ η).mpr (positive_set_m hR rule φ (sigma_positive_m hφ) η)

/-- 两个理论在任意数域及集域上的模型性等价。 -/
theorem models_iff_m : Theory.Models L RangeTheory ↔ Theory.Models L ACA :=
  ⟨fun h => RCA0.SigmaComp.models_iff_m.mp (sigma_models_m h),
    fun h => Theory.models_insert.mpr ⟨derives_m.sound h Env.empty, models_rca_m h⟩⟩

/-- Hilbert 推导等价保留自由数、集变量与有限局部假设。 -/
theorem derives_iff_m {Γ : Context τ Δ} {φ : OpenFormula τ Δ} :
    Derives RangeTheory Γ φ ↔ Derives ACA Γ φ :=
  Z2.derives_iff_models_m (fun _ => models_iff_m)

end YesMetaZFC.Model.Arithmetic.ACA0.Range
