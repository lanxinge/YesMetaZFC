import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms

/-! # Σ⁰₁ 分离模式 -/
namespace YesMetaZFC.Logic.Arithmetic.RCA0.Separation
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
local_alias "S" => Z2.sort_m.set
variable {Δ : SortContext τ}

/-- 两个定义不交时，存在一个集包含第一侧并避开第二侧。 -/
noncomputable def separate_m (φ ψ : OpenFormula τ (N :: Δ)) : OpenFormula τ Δ :=
  let hit := Z2.mem_m (Γ := []) (Δ := N :: S :: Δ) (.fvar .here) (.fvar (.there .here))
  .imp ((Formula.imp φ (.neg ψ)).forallFreeTop N)
    ((((Formula.imp (Z2.insert_m φ) hit).conj (.imp (Z2.insert_m ψ) (.neg hit))).forallFreeTop N).existsFreeTop S)

inductive axiom_m : Sentence τ → Prop where
  | base {θ : Sentence τ} : RCA0.theory_m θ → axiom_m θ
  | separate {Δ : SortContext τ} (φ ψ : OpenFormula τ (N :: Δ)) :
      Sigma1_m φ → Sigma1_m ψ → axiom_m (Metatheory.Formula.forall_close (separate_m φ ψ))

noncomputable def theory_m : Theory τ := axiom_m

end YesMetaZFC.Logic.Arithmetic.RCA0.Separation
