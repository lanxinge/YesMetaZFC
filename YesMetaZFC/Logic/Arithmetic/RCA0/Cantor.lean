import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms
import YesMetaZFC.Logic.Arithmetic.Z2.Pairing

/-! # Cantor 空间柱覆盖存在有限子覆盖的对象句 -/
namespace YesMetaZFC.Logic.Arithmetic.RCA0.Cantor
open FirstOrder ACA0.Tree
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
local_alias "S" => Z2.sort_m.set
variable {Γ Δ : SortContext τ}

noncomputable def word_m (B : Variable Δ S) (n a : Num_m Γ Δ) : Formula τ Γ Δ := walk_m (direction_m B) root_m n a

/-- j 属于覆盖集，且 j 的第二分量是 B 的某个有限前缀。 -/
noncomputable def hit_m (C B : Variable Δ S) (j : Num_m Γ Δ) : Formula τ Γ Δ :=
  .conj (Z2.mem_m j (.fvar C)) (.existsE N (.existsE N (.existsE N (.conj
    (Z2.Pairing.pair_m (.bvar (.there (.there .here))) (.bvar (.there .here)) (((j.weakenBound N).weakenBound N).weakenBound N))
    (word_m B (.bvar .here) (.bvar (.there .here)))))))

noncomputable def cover_m : OpenFormula τ [S] :=
  (Formula.existsE N (hit_m (Δ := [S,S]) (.there .here) .here (.bvar .here))).forallFreeTop S

noncomputable def finite_m : OpenFormula τ [S] :=
  ((ex_lt_m (.fvar (.there .here)) (hit_m (Δ := [S,N,S]) (.there (.there .here)) .here (.bvar .here))).forallFreeTop S).existsFreeTop N

noncomputable def compact_m : Sentence τ := (Formula.imp cover_m finite_m).forallFreeTop S

noncomputable def theory_m : Theory τ := Theory.insert compact_m RCA0.theory_m

end YesMetaZFC.Logic.Arithmetic.RCA0.Cantor
