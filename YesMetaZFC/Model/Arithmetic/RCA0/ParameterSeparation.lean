import YesMetaZFC.Model.Arithmetic.RCA0.ParameterConservativity

/-! # 带集参数保守性的两个严格边界

两个具有相同成员的标签反驳外延性。只含唯一空集的外延模型则反驳全集存在。
两者的数域都是标准自然数。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Parameters
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num

private noncomputable def tags_l : Structure.{0,0,0,0} τ where
  Carrier | .num => Nat | .set => Bool
  nonempty | .num => ⟨0⟩ | .set => ⟨false⟩
  funcInterp
    | .zero, .nil => 0
    | .succ, .cons n .nil => n+1
    | .add, .cons m (.cons n .nil) => m+n
    | .mul, .cons m (.cons n .nil) => m*n
  relInterp | .mem, .cons _ (.cons _ .nil) => False

private noncomputable def numbers_l : Str_iso standard_m (Z2.reduct_m tags_l) where
  map | .num, n => n
  inverse | .num, n => n
  map_injective | .num => fun _ _ h => h
  left_inv | .num, _ => rfl
  right_inv | .num, _ => rfl
  relation_iff r := nomatch r
  function_eq
    | .zero, .nil | .succ, .cons _ .nil | .add, .cons _ (.cons _ .nil) | .mul, .cons _ (.cons _ .nil) => rfl

theoremₛ ext_not_derivable_m : ¬Derives ParamInd.theory_m [] Logic.Arithmetic.Z2.extensionality_m := by
  intro h
  have no : false = true := h.sound (standard_induction_m numbers_l) Env.empty (by intro χ hc; cases hc)
    (show Z2.set_l tags_l from false) (show Z2.set_l tags_l from true) (fun _ => Iff.rfl)
  cases no

/-- 一个集合存在量词足以区分仅含外延性及带参数归纳的理论与 RCA₀。 -/
theoremₛ full_set_separates_m :
    Derives Logic.Arithmetic.RCA0.theory_m [] (Logic.Arithmetic.Z2.comprehension_m (.truth : OpenFormula τ [N])) ∧
    ¬Derives theory_m [] (Logic.Arithmetic.Z2.comprehension_m (.truth : OpenFormula τ [N])) := by
  let p : OpenFormula τ [N] := .truth
  constructor
  · apply FirstOrder.Completeness.strong_completeness (Automation.SyntaxNatCoding.schedule Z2.Completeness.coding_m)
    intro L hL
    have rule := (Automation.ModelClosure.forall_close_iff _).mp (hL _ (.comprehension p p (.bounded .truth) (.bounded .truth))) Env.empty
    exact rule ((Formula.satisfies_forallFreeTop _ (Formula.iff p p)).mpr (fun _ => Iff.rfl))
  · intro h
    let L := ISigma1.EmptySets.structure_l standard_m
    have weak : Theory.Models L theory_m := Theory.models_insert.mpr
      ⟨(fun X Y e => Subtype.ext (funext (fun n => propext (e n)))), omega_induction_m _ _⟩
    obtain ⟨Y, hy⟩ := (Z2.comprehension_sat_m p (Env.empty (M := L))).mp (h.sound weak Env.empty (by intro χ hc; cases hc))
    exact Y.property (0 : Nat) ((hy (0 : Nat)).mpr trivial)

end YesMetaZFC.Model.Arithmetic.RCA0.Parameters
