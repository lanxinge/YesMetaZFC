import YesMetaZFC.Logic.Arithmetic.ACA0.RangeGraph
import YesMetaZFC.Model.Arithmetic.PA.PairingBounds
import YesMetaZFC.Model.Arithmetic.RCA0.BoundedMinimum
import YesMetaZFC.Model.Arithmetic.Z2.Pairing
import YesMetaZFC.Tactic.ObtainDep

/-! # 有界单射图在任意数域中的解释

配对码界定其两个坐标。每个命中点由索引及其最小见证确定，
而两个不同首坐标的输出标记把命中与备用输出分开。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Range.Graph
open Logic FirstOrder Logic.Arithmetic.ACA0.Range.Graph Logic.Arithmetic.RCA0
open Logic.Arithmetic.Z2.Pairing (pair_m)
open YesMetaZFC.Model.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Γ Δ Θ : SortContext τ}
local_alias "D" => Z2.num_l L
local_alias "M" => Z2.reduct_m L
local_alias "P₀" => Z2.zero_l L
local_alias "P₁" => Z2.succ_l (Z2.zero_l L)
local_alias "Pair" => Pairing.graph_l (ℳ := M)

noncomputable def Read_d (φ : Matrix_m Δ) (η : Env L [] Δ) (i x : D) : Prop :=
  φ.satisfies ((η.pushFree i).pushFree x)

noncomputable def First_d (P : D → D → Prop) (i x : D) : Prop :=
  P i x ∧ ∀ y : D, Z2.lt_l y x → ¬ P i y

noncomputable def Hit_d (P : D → D → Prop) (t i : D) : Prop :=
  ∃ x : D, Pair i x t ∧ First_d (L := L) P i x

noncomputable def Output_d (P : D → D → Prop) (t y : D) : Prop :=
  (∃ i : D, Hit_d (L := L) P t i ∧ Pair P₀ i y) ∨
    ((¬ ∃ i : D, Hit_d (L := L) P t i) ∧ Pair P₁ t y)

/-- 任一配对的两个坐标都在码的后继之下。 -/
private theorem pair_lt_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) {a b z : D}
    (h : Pair a b z) : Z2.lt_l a (Z2.succ_l z) ∧ Z2.lt_l b (Z2.succ_l z) :=
  let e := PA.Pairing.coordinates_m hO h
  ⟨(PA.lt_succ_m hO).mpr e.1, (PA.lt_succ_m hO).mpr e.2⟩

private theorem restrict_ex_m {b : D} {P : D → Prop} (h : ∀ x, P x → Z2.lt_l x b) :
    (∃ x, Z2.lt_l x b ∧ P x) ↔ ∃ x, P x :=
  ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, h x e, e⟩⟩

private theorem read_sat_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (η : Env L [] Δ) (ν : Env L Γ Θ)
    (e : ∀ {s} (v : Variable Δ s), ν.freeVal (r v) = η.freeVal v) (i x : Term τ Γ Θ N) :
    (read_m φ r i x).satisfies ν ↔ Read_d φ η (i.eval ν) (x.eval ν) := by
  unfold read_m Read_d
  apply (Formula.satisfies_substitute ν (.map (fun {s} (v : Variable ([] : SortContext τ) s) => nomatch v) (args_m r i x)) φ).trans
  apply Iff.of_eq
  apply congrArg (fun ρ => φ.satisfies ρ)
  apply Env.ext
  · intro s v; cases v
  · intro s v
    cases v with
    | here => rfl
    | there v =>
      cases v with
      | here => rfl
      | there v => exact e v

private theorem first_sat_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (η : Env L [] Δ) (ν : Env L Γ Θ)
    (e : ∀ {s} (v : Variable Δ s), ν.freeVal (r v) = η.freeVal v) (i x : Term τ Γ Θ N) :
    (first_m φ r i x).satisfies ν ↔ First_d (L := L) (Read_d φ η) (i.eval ν) (x.eval ν) := by
  unfold first_m First_d
  apply and_congr (read_sat_m φ r η ν e i x)
  apply (Internal.all_m ν x _).trans
  refine forall_congr' fun w => imp_congr Iff.rfl (not_congr ?_)
  have h := read_sat_m φ r η (ν.pushBound w) (fun v => e v) (i.weakenBound N) (.bvar .here)
  rwa [Term.eval_weakenBound] at h

private theorem hit_sat_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (φ : Matrix_m Δ)
    (r : VariableRenaming Δ Θ) (η : Env L [] Δ) (ν : Env L Γ Θ)
    (e : ∀ {s} (v : Variable Δ s), ν.freeVal (r v) = η.freeVal v) (t i : Term τ Γ Θ N) :
    (hit_m φ r t i).satisfies ν ↔ Hit_d (L := L) (Read_d φ η) (t.eval ν) (i.eval ν) := by
  have read (x : D) := first_sat_m φ r η (ν.pushBound x) (fun v => e v) (i.weakenBound N) (.bvar .here)
  unfold hit_m Hit_d
  apply (Internal.ex_m ν _ _).trans
  refine Iff.trans (exists_congr (fun x => and_congr Iff.rfl ?_)) (restrict_ex_m (L := L) ?_)
  · simp only [Formula.satisfies, Z2.Pairing.graph_m, read, Term.eval_weakenBound]
    rfl
  · exact fun _ h => (pair_lt_m hO h.1).2

private theorem output_sat_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (φ : Matrix_m Δ)
    (r : VariableRenaming Δ Θ) (η : Env L [] Δ) (ν : Env L Γ Θ)
    (e : ∀ {s} (v : Variable Δ s), ν.freeVal (r v) = η.freeVal v) (t y : Term τ Γ Θ N) :
    (output_m φ r t y).satisfies ν ↔ Output_d (L := L) (Read_d φ η) (t.eval ν) (y.eval ν) := by
  have below {i : D} (h : Hit_d (L := L) (Read_d φ η) (t.eval ν) i) : Z2.lt_l i (Z2.succ_l (t.eval ν)) := by
    obtain_dep ⟨x, h, _⟩ := h
    exact (pair_lt_m hO h).1
  have read (i : D) := hit_sat_m hO φ r η (ν.pushBound i) (fun v => e v) (t.weakenBound N) (.bvar .here)
  simp only [output_m, Output_d, Formula.satisfies, Internal.ex_m, Z2.Pairing.graph_m, read, Term.eval_weakenBound]
  change ((∃ i : D, Z2.lt_l i (Z2.succ_l (t.eval ν)) ∧ Hit_d (L := L) (Read_d φ η) (t.eval ν) i ∧ Pair P₀ i (y.eval ν)) ∨
    ((¬ ∃ i : D, Z2.lt_l i (Z2.succ_l (t.eval ν)) ∧ Hit_d (L := L) (Read_d φ η) (t.eval ν) i) ∧ Pair P₁ (t.eval ν) (y.eval ν))) ↔ _
  exact or_congr (restrict_ex_m (fun _ h => below h.1)) (and_congr (not_congr (restrict_ex_m (fun _ => below))) Iff.rfl)

theorem graph_sat_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (φ : Matrix_m Δ) (η : Env L [] Δ) (z : D) :
    (graph_m φ).satisfies (η.pushFree z) ↔ ∃ t y : D, Pair t y z ∧ Output_d (L := L) (Read_d φ η) t y := by
  have read (t y : D) := output_sat_m hO φ (fun v => .there v) η (((η.pushFree z).pushBound t).pushBound y)
    (fun _ => rfl) (.bvar (.there .here)) (.bvar .here)
  simp only [graph_m, Internal.ex_m, Formula.satisfies, Z2.Pairing.graph_m, read]
  change (∃ t : D, Z2.lt_l t (Z2.succ_l z) ∧ ∃ y : D, Z2.lt_l y (Z2.succ_l z) ∧
    Pair t y z ∧ Output_d (L := L) (Read_d φ η) t y) ↔ _
  refine ⟨fun ⟨t, _, y, _, h, e⟩ => ⟨t, y, h, e⟩, ?_⟩
  rintro ⟨t, y, h, e⟩
  obtain_dep ⟨ht, hy⟩ := pair_lt_m hO h
  exact_pack ⟨t, ht, y, hy, h, e⟩

variable {P : Z2.num_l L → Z2.num_l L → Prop}

private theorem hit_index_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {t i j : D}
    (a : Hit_d (L := L) P t i) (b : Hit_d (L := L) P t j) : i = j := by
  obtain_dep ⟨x, ha, _⟩ := a
  obtain_dep ⟨y, hb, _⟩ := b
  exact (PA.Pairing.injective_m hD i x j y ha hb).1

private theorem hit_input_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {t u i : D}
    (a : Hit_d (L := L) P t i) (b : Hit_d (L := L) P u i) : t = u := by
  obtain_dep ⟨x, ha, sa⟩ := a
  obtain_dep ⟨y, hb, sb⟩ := b
  have e := Internal.minimum_unique_m (L := L) hD sa.1 sb.1 sa.2 sb.2
  subst y
  exact Pairing.unique_m ha hb

private theorem distinct_tags_m (hQ : Theory.Models M Logic.Arithmetic.Q.theory_m) : P₀ ≠ P₁ :=
  (Q.nonzero_m hQ P₀).symm

theorem output_total_m (t : D) : ∃ y : D, Output_d (L := L) P t y := by
  by_cases h : ∃ i : D, Hit_d (L := L) P t i
  · obtain_dep ⟨i, hi⟩ := h
    obtain_dep ⟨y, hy⟩ := Pairing.total_m (ℳ := M) P₀ i
    exact ⟨y, .inl ⟨i, hi, hy⟩⟩
  · obtain_dep ⟨y, hy⟩ := Pairing.total_m (ℳ := M) P₁ t
    exact ⟨y, .inr ⟨h, hy⟩⟩

theorem output_functional_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {t y z : D}
    (a : Output_d (L := L) P t y) (b : Output_d (L := L) P t z) : y = z := by
  rcases a with ⟨i, hi, ha⟩ | ⟨ha, hy⟩
  · rcases b with ⟨j, hj, hb⟩ | ⟨hb, _⟩
    · have e := hit_index_m hD hi hj
      subst j
      exact Pairing.unique_m ha hb
    · exact (hb ⟨i, hi⟩).elim
  · rcases b with ⟨j, hj, _⟩ | ⟨_, hz⟩
    · exact (ha ⟨j, hj⟩).elim
    · exact Pairing.unique_m hy hz

theorem output_injective_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {t u y : D}
    (a : Output_d (L := L) P t y) (b : Output_d (L := L) P u y) : t = u := by
  have distinct := distinct_tags_m (L := L) (Fragment.robinson_m (ISigma1.qf_m hD))
  rcases a with ⟨i, hi, ha⟩ | ⟨_, ha⟩ <;> rcases b with ⟨j, hj, hb⟩ | ⟨_, hb⟩
  · have e := (PA.Pairing.injective_m hD _ _ _ _ ha hb).2
    subst j
    exact hit_input_m hD hi hj
  · exact (distinct (PA.Pairing.injective_m hD _ _ _ _ ha hb).1).elim
  · exact (distinct (PA.Pairing.injective_m hD _ _ _ _ hb ha).1).elim
  · exact (PA.Pairing.injective_m hD _ _ _ _ ha hb).2

/-- 首坐标为零的配对直接给出第二坐标的平方。 -/
theorem zero_square_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (i : D) :
    Pair P₀ i (mul_l (ℳ := M) i i) := by
  have hQ := Fragment.robinson_m hO
  by_cases h : i = P₀
  · subst i
    exact .inr ⟨Internal.no_lt_zero_m hO _, (Q.add_zero_m hQ _).trans (Q.add_zero_m hQ _)⟩
  · exact .inl ⟨PA.zero_lt_m hO h, Q.add_zero_m hQ _⟩

/-- 零标记出现在值域中，当且仅当对应索引有命中输入。 -/
theorem zero_tag_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {i y : D} (p : Pair P₀ i y) :
    (∃ t : D, Output_d (L := L) P t y) ↔ ∃ t : D, Hit_d (L := L) P t i := by
  refine ⟨?_, fun ⟨t, h⟩ => ⟨t, .inl ⟨i, h, p⟩⟩⟩
  rintro ⟨t, ⟨j, h, q⟩ | ⟨_, q⟩⟩
  · have e := (PA.Pairing.injective_m hD _ _ _ _ p q).2
    exact ⟨t, e.symm ▸ h⟩
  · exact (distinct_tags_m (L := L) (Fragment.robinson_m (ISigma1.qf_m hD)) (PA.Pairing.injective_m hD _ _ _ _ p q).1).elim

end YesMetaZFC.Model.Arithmetic.ACA0.Range.Graph
