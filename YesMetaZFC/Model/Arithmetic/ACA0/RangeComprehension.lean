import YesMetaZFC.Logic.Arithmetic.ACA0.InjectionRange
import YesMetaZFC.Model.Arithmetic.Z2.Pairing
import YesMetaZFC.Model.Arithmetic.ACA0.RangeGraph
import YesMetaZFC.Model.Arithmetic.ACA0.Rules
import YesMetaZFC.Model.Arithmetic.RCA0.SigmaArithmetic

section _merged_0_RangeRelation
/-! # 集合编码的单射与值域闭句 -/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Range
open Logic FirstOrder Logic.Arithmetic.ACA0.Range
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {L : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}
local_alias "D" => Z2.num_l L
local_alias "M" => Z2.reduct_m L

noncomputable def Edge_d (G : Z2.set_l L) (x y : D) : Prop := ∃ z, Pairing.graph_l (ℳ := M) x y z ∧ Z2.mem_l z G

theorem edge_relation_m (η : Env L Γ Δ) (G : Term τ Γ Δ S) (x y : Term τ Γ Δ N) :
    (edge_m G x y).satisfies η ↔ Edge_d (G.eval η) (x.eval η) (y.eval η) := by
  simp only [edge_m, Formula.satisfies, Z2.Pairing.graph_m, Logic.Arithmetic.Z2.mem_m, Term.eval, Arguments.eval,
    Term.eval_weakenBound, Edge_d]
  rfl

theorem relation_range_m (rule : range_m.TrueIn L) (G : Z2.set_l L) {R : D → D → Prop}
    (eq : ∀ x y, Edge_d G x y ↔ R x y) (total : ∀ x, ∃ y, R x y)
    (single : ∀ {x y z}, R x y → R x z → y=z) (inj : ∀ {x y z}, R x z → R y z → x=y) :
    ∃ Y : Z2.set_l L, ∀ y, Z2.mem_l y Y ↔ ∃ x, R x y := by
  let η : Env L [] [S] := Env.empty.pushFree G
  have h := (Automation.ModelClosure.forall_close_iff _).mp rule η
  have hg : injection_m.satisfies η := by
    simp only [injection_m, Formula.satisfies, edge_relation_m]
    exact ⟨fun x => (total x).imp (fun y hy => (eq x y).mpr hy), fun x y z =>
      ⟨fun a b => single ((eq x y).mp a) ((eq x z).mp b), fun a b => inj ((eq x z).mp a) ((eq y z).mp b)⟩⟩
  obtain_dep ⟨Y, hy⟩ := (Z2.comprehension_sat_m image_m η).mp (h hg)
  refine ⟨Y, fun y => (hy y).trans ?_⟩
  simp only [image_m, Formula.satisfies, edge_relation_m]
  exact exists_congr (fun x => eq x y)

end YesMetaZFC.Model.Arithmetic.ACA0.Range
end _merged_0_RangeRelation

section _merged_1_RangeComprehension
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
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
local_alias "RCA" => Logic.Arithmetic.RCA0.theory_m
local_alias "ACA" => Logic.Arithmetic.ACA0.theory_m
local_alias "RangeTheory" => Logic.Arithmetic.ACA0.Range.theory_m
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ}
local_alias "D" => Z2.num_l L
local_alias "M" => Z2.reduct_m L
local_alias "Pair" => Pairing.graph_l (ℳ := M)

/-- 每个带混合参数的有界公式都在模型的集域中有截面。 -/
noncomputable def BoundedSets_d (L : Structure.{0,0,0,u} τ) : Prop :=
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
  obtain_dep ⟨G, hG⟩ := hc (graph_m φ) (graph_bound_m hφ) η
  have graph (t y : D) : Edge_d G t y ↔ Output_d (L := L) P t y := by
    constructor
    · rintro ⟨z, p, hp⟩
      obtain_dep ⟨u, v, q, hq⟩ := (graph_sat_m hO φ η z).mp ((hG z).mp hp)
      obtain ⟨rfl, rfl⟩ := PA.Pairing.injective_m hD t y u v p q
      exact hq
    · intro h
      obtain_dep ⟨z, hz⟩ := Pairing.total_m (ℳ := M) t y
      exact ⟨z, hz, (hG z).mpr ((graph_sat_m hO φ η z).mpr ⟨t, y, hz, h⟩)⟩
  obtain_dep ⟨Y, hy⟩ := relation_range_m rule G graph (output_total_m (L := L) (P := P))
    (output_functional_m (L := L) hD) (output_injective_m (L := L) hD)
  have hit (i : D) : (∃ t : D, Hit_d (L := L) P t i) ↔ ∃ x : D, P i x := by
    constructor
    · rintro ⟨_, x, _, h⟩
      exact ⟨x, h.1⟩
    · intro h
      obtain_dep ⟨x, hx, hm⟩ := Internal.minimum_m hI φ hφ (η.pushFree i) h
      obtain_dep ⟨t, ht⟩ := Pairing.total_m (ℳ := M) i x
      exact ⟨t, x, ht, hx, hm⟩
  let i : OpenTerm τ [N,S] N := .fvar .here
  let pull : OpenFormula τ [N,S] := Logic.Arithmetic.Z2.mem_m (Logic.Arithmetic.Z2.mul_m i i) (.fvar (.there .here))
  obtain_dep ⟨X, hx⟩ := hc pull (.mem _ _) (Env.empty.pushFree Y)
  refine ⟨X, fun i => (hx i).trans ?_⟩
  exact (hy _).trans ((zero_tag_m hD (zero_square_m hO i)).trans (hit i))

theorem positive_set_m (hR : Theory.Models L RCA) (rule : range_m.TrueIn L)
    (φ : OpenFormula τ (N :: Δ)) (hφ : Positive_m φ) (η : Env L [] Δ) :
    ∃ X : Z2.set_l L, ∀ i : D, Z2.mem_l i X ↔ φ.satisfies (η.pushFree i) := by
  have hI : Theory.Models L ParamInd.theory_m := fun θ hθ => hR θ (ParamInd.rca_extends_m hθ)
  obtain_dep ⟨ψ, hp, ep⟩ := exists_bounded_m.{u} hφ
  have hD : Theory.Models L ParamInd.delta_theory_m := fun θ hθ => hI θ (ParamInd.extends_delta_m hθ)
  obtain_dep ⟨X, hx⟩ := bounded_projection_m hD (bounded_sets_m hR) rule ψ hp η
  exact ⟨X, fun i => (hx i).trans (ep L hI (η.pushFree i))⟩

theorem sigma_models_m (h : Theory.Models L RangeTheory) : Theory.Models L Logic.Arithmetic.RCA0.SigmaComp.theory_m := by
  obtain_dep ⟨rule, hR⟩ := Theory.models_insert.mp h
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
end _merged_1_RangeComprehension
