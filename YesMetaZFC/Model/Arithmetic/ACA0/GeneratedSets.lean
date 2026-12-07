import YesMetaZFC.Model.Arithmetic.ACA0.Rules
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain

/-! # 带指定集合参数的算术闭包

每个新集合由一个真实算术公式及有限个已生成的集参数定义。公式的解释可在
全谓词结构中进行，因为数域满射的嵌入保持所有算术公式，包括集参数等同。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0
set_option autoImplicit false
universe u v
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "σ" => Logic.Arithmetic.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set

theorem absolute_m {M : Structure.{0,0,0,u} τ} {L : Structure.{0,0,0,v} τ} (e : Str_emb M L)
    (num : Function.Surjective (e.map N)) {Γ Δ : SortContext τ} (φ : Formula τ Γ Δ) (h : arith_m φ) (η : Env M Γ Δ) :
    φ.satisfies η ↔ φ.satisfies (η.map e.map) := by
  apply e.formula_iff_on_m (allow := number_sort_m) _ φ h η
  intro s hs
  cases s with
  | num => exact num
  | set => cases hs

theorem section_map_m {M : Structure.{0,0,0,u} τ} {L : Structure.{0,0,0,v} τ} (e : Str_emb M L)
    (num : Function.Surjective (e.map N)) {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) (h : arith_m φ)
    (η : Env M [] Δ) (n : Z2.num_l M) :
    φ.satisfies (η.pushFree n) ↔ φ.satisfies ((η.map e.map).pushFree (e.map N n)) := by
  apply (absolute_m e num φ h (η.pushFree n)).trans
  exact Iff.of_eq (congrArg (fun ρ => φ.satisfies ρ) (Env.map_pushFree (ℳ := M) (𝒩 := L) (s := N) e.map η n))

namespace Generated
variable (M : Structure.{0,0,0,u} σ)
local notation "𝒟" => num_l M
local notation "ℱ" => (𝒟 → Prop) → Prop

noncomputable abbrev full_l := Z2.set_structure_l M (fun _ => True) ⟨⟨fun _ => False, trivial⟩⟩

/-- 每个构造步骤的数、集参数由公式的有限自由上下文给出。 -/
inductive Gen_d (A : ℱ) : (𝒟 → Prop) → Prop where
  | seed {P} : A P → Gen_d A P
  | section_m {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) (h : arith_m φ) (η : Env (full_l M) [] Δ) :
      (∀ i : Variable Δ S, Gen_d A (η.freeVal i).val) →
      Gen_d A (fun n => φ.satisfies (η.pushFree (show Z2.num_l (full_l M) from n)))

variable {M}

theorem nonempty_m (M : Structure.{0,0,0,u} σ) (A : (num_l M → Prop) → Prop) : Nonempty {P // Gen_d M A P} :=
  ⟨⟨fun _ => False, .section_m (Δ := []) .falsum rfl Env.empty (fun i => nomatch i)⟩⟩

noncomputable abbrev structure_l (M : Structure.{0,0,0,u} σ) (A : (num_l M → Prop) → Prop) :=
  Z2.set_structure_l M (Gen_d M A) (nonempty_m M A)

noncomputable def Collect_d (M : Structure.{0,0,0,u} σ) (C : (num_l M → Prop) → Prop) (hC : Nonempty {P // C P}) : Prop :=
  ∀ {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)), arith_m φ → ∀ η : Env (Z2.set_structure_l M C hC) [] Δ,
    C (fun n => φ.satisfies (η.pushFree (show Z2.num_l (Z2.set_structure_l M C hC) from n)))

theorem collect_of_model_m {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}
    (h : Theory.Models (Z2.set_structure_l M C hC) theory_m) : Collect_d M C hC := by
  intro Δ φ hφ η
  obtain_dep ⟨Y, e⟩ := collect_m h φ hφ η
  exact (funext (fun n => propext (e n))) ▸ Y.property

private noncomputable abbrev toFull_l {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}} :=
  Z2.set_inclusion_l M (hC := hC) (D := fun _ => True) (hD := (full_l M).nonempty S) (fun _ _ => trivial)

theorem reassign_iff_m {C D : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}} {hD : Nonempty {P // D P}}
    {Δ : SortContext τ} (η : Env (Z2.set_structure_l M C hC) [] Δ)
    (ok : ∀ i : Variable Δ S, D (η.freeVal i).val) (φ : OpenFormula τ Δ) (hφ : arith_m φ) :
    φ.satisfies η ↔ φ.satisfies (Z2.reassign_l M (hD := hD) η ok) := by
  let ν := Z2.reassign_l M (hD := hD) η ok
  let e := toFull_l (M := M) (hC := hC)
  let d := toFull_l (M := M) (hC := hD)
  have eq : η.map e.map = ν.map d.map := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases s <;> rfl
  exact (absolute_m e (fun n => ⟨n, rfl⟩) φ hφ η).trans ((Iff.of_eq (congrArg (fun ρ => φ.satisfies ρ) eq)).trans
    (absolute_m d (fun n => ⟨n, rfl⟩) φ hφ ν).symm)

private theorem section_full_m {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}
    {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) (hφ : arith_m φ)
    (η : Env (Z2.set_structure_l M C hC) [] Δ) (n : 𝒟) :
    φ.satisfies (η.pushFree (show Z2.num_l (Z2.set_structure_l M C hC) from n)) ↔
      φ.satisfies ((η.map (toFull_l (hC := hC)).map).pushFree (show Z2.num_l (full_l M) from n)) :=
  section_map_m (toFull_l (hC := hC)) (fun x => ⟨x, rfl⟩) φ hφ η n

theorem closed_m (M : Structure.{0,0,0,u} σ) (A : (num_l M → Prop) → Prop) :
    Collect_d M (Gen_d M A) (nonempty_m M A) := by
  intro Δ φ hφ η
  let ν := η.map (toFull_l (hC := nonempty_m M A)).map
  have gen := Gen_d.section_m (M := M) (A := A) φ hφ ν (fun i => (η.freeVal i).property)
  have same := funext (fun n => propext (section_full_m φ hφ η n))
  exact same ▸ gen

theorem least_m {A C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}
    (closed : Collect_d M C hC) (inc : ∀ P, A P → C P) {P : 𝒟 → Prop} (h : Gen_d M A P) : C P := by
  induction h with
  | seed h => exact inc _ h
  | @section_m Δ φ hφ η params ih =>
    let ν := Z2.reassign_l M (hD := hC) η ih
    have eq : ν.map (toFull_l (hC := hC)).map = η := by
      apply Env.ext
      · intro s v; cases v
      · intro s v; cases s <;> rfl
    have same := funext (fun n => propext (section_full_m φ hφ ν n))
    rw [eq] at same
    exact same ▸ closed φ hφ ν

end Generated
end YesMetaZFC.Model.Arithmetic.ACA0
