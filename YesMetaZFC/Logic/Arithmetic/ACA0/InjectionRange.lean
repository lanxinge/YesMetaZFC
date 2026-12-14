import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms
import YesMetaZFC.Logic.Arithmetic.Z2.Pairing

/-! # 每个数到数的单射都有值域的对象语言闭句 -/
namespace YesMetaZFC.Logic.Arithmetic.ACA0.Range
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
local_alias "S" => Z2.sort_m.set
variable {Γ Δ : SortContext τ}

/-- 用一个数集的成员关系读取其所编码的二元图。 -/
noncomputable def edge_m (G : Term τ Γ Δ S) (x y : Term τ Γ Δ N) : Formula τ Γ Δ :=
  .existsE N (.conj (Z2.Pairing.pair_m (x.weakenBound N) (y.weakenBound N) (.bvar .here))
    (Z2.mem_m (.bvar .here) (G.weakenBound N)))

private noncomputable abbrev graph_m : Term τ Γ [S] S := .fvar .here

noncomputable def injection_m : OpenFormula τ [S] :=
  let x : Term τ [N,N,N] [S] N := .bvar (.there (.there .here))
  let y : Term τ [N,N,N] [S] N := .bvar (.there .here)
  let z : Term τ [N,N,N] [S] N := .bvar .here
  .conj (.forallE N (.existsE N (edge_m graph_m (.bvar (.there .here)) (.bvar .here))))
    (.forallE N (.forallE N (.forallE N (.conj
      (.imp (edge_m graph_m x y) (.imp (edge_m graph_m x z) (.equal y z)))
      (.imp (edge_m graph_m x z) (.imp (edge_m graph_m y z) (.equal x y)))))))

noncomputable def image_m : OpenFormula τ [N,S] :=
  .existsE N (edge_m (.fvar (.there .here)) (.bvar .here) (.fvar .here))

noncomputable def range_m : Sentence τ :=
  Metatheory.Formula.forall_close (Formula.imp injection_m (Z2.comprehension_m image_m))

noncomputable def theory_m : Theory τ := Theory.insert range_m RCA0.theory_m

/-- ACA₀ 的算术理解直接推出此闭句。 -/
theoremₛ derives_m : Provable ACA0.theory_m range_m := by
  apply Metatheory.Derives.forall_close_of_derives
  apply Derives.imp_intro
  exact Derives.of_provable (Metatheory.Derives.forall_close_open _ (Derives.theory_axiom
    (ACA0.axiom_m.comprehension image_m (by rfl))))

end YesMetaZFC.Logic.Arithmetic.ACA0.Range
