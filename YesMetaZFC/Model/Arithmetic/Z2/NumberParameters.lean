import YesMetaZFC.Model.Arithmetic.Z2.SetDomain

/-! # 数参数赋值在单、双排序语言间的转移 -/
namespace YesMetaZFC.Model.Arithmetic.Z2
open Logic FirstOrder
open Logic.Arithmetic.PA.Translation (context_m)
open Logic.Arithmetic.PA.Translation renaming formula_m → image_m
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.sort_m.num
variable {𝒩 : Structure.{0,0,0,u} τ}

/-- 数域约化保留所有数参数赋值。 -/
theorem lift_env_m {P : SortContext σ} (η : Env (Z2.reduct_m 𝒩) [] P) :
    ∃ ν : Env 𝒩 [] (context_m P), Z2.environment_m (Γ := []) (Δ := P) ν = η := by
  induction P with
  | nil => exact ⟨Env.empty, Z2.environment_empty_m.trans (Env.ext (fun v => nomatch v) (fun v => nomatch v))⟩
  | cons s P ih =>
    let a : Env (Z2.reduct_m 𝒩) [] P := ⟨η.boundVal, fun v => η.freeVal (.there v)⟩
    obtain ⟨ν, hν⟩ := ih a
    refine ⟨ν.pushFree (show Z2.num_l 𝒩 from η.freeVal .here), ?_⟩
    apply (Z2.environment_free_m (Γ := []) (Δ := P) s ν (η.freeVal .here)).trans
    rw [hν]
    apply Env.ext
    · intro t v; cases v
    · intro t v; cases v <;> rfl

theorem image_section_m {P : SortContext σ} (φ : OpenFormula σ (N :: P))
    (ν : Env 𝒩 [] (context_m P)) (n : Z2.num_l 𝒩) :
    (image_m φ).satisfies (ν.pushFree n) ↔
      φ.satisfies ((Z2.environment_m (Γ := []) (Δ := P) ν).pushFree n) := by
  apply (Z2.formula_sat_m (ν.pushFree n) φ).trans
  exact Iff.of_eq (congrArg (fun a => φ.satisfies a) (Z2.environment_free_m (Γ := []) (Δ := P) N ν n))

theorem set_section_m {M : Structure.{0,0,0,u} σ} {C : (Arithmetic.num_l M → Prop) → Prop}
    {hC : Nonempty {X // C X}} {P : SortContext σ} (φ : OpenFormula σ (N :: P)) (η : Env M [] P) :
    ∃ ν : Env (set_structure_l M C hC) [] (context_m P), ∀ n : Arithmetic.num_l M,
      (image_m φ).satisfies (ν.pushFree (show num_l (set_structure_l M C hC) from n)) ↔ φ.satisfies (η.pushFree n) := by
  let e := set_reduct_iso_l M (hC := hC)
  obtain ⟨ν, hν⟩ := lift_env_m (η.map e.map)
  refine ⟨ν, fun n => ?_⟩
  have left := image_section_m φ ν n
  rw [hν] at left
  have right := e.toStr_emb.formula_iff e.surjective φ (η.pushFree n)
  rw [Env.map_pushFree] at right
  exact left.trans right.symm

end YesMetaZFC.Model.Arithmetic.Z2
