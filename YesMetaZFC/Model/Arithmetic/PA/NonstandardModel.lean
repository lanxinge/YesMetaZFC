import YesMetaZFC.Model.Arithmetic.PA.TypeRealization
import YesMetaZFC.Model.FirstOrder.TermGenerated

/-! # 真实算术的可数非标准初等模型

在原数域中，每个有限数码排除表都能由更大的数码满足。可数类型实现给出
一个排除全部标准数码的元素；闭项参数消去把真实算术的闭句等价提升到初等嵌入。
-/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num

private noncomputable def outside_m (n : Nat) : Types.Unary_m := .neg (.equal (.fvar .here) (numeral_m n))

private theorem outside_sat_m (M : Structure.{0,0,0,u} σ) (n : Nat) (a : num_l M) :
    (outside_m n).satisfies (Env.empty.pushFree a) ↔ a ≠ Numeral.value_l n := by
  simp only [outside_m, Formula.satisfies, Numeral.eval_m]
  rfl

private noncomputable def outside_d (p : Types.Unary_m) : Prop := ∃ n, p = outside_m n

private theorem finite_outside_m {M : Structure.{0,0,0,u} σ} (inj : Function.Injective (Numeral.value_l (ℳ := M))) :
    Types.Finite_d M outside_d := by
  apply Types.finite_instances_m M outside_m
  intro k
  exact ⟨Numeral.value_l k, fun i hi => (outside_sat_m M i _).mpr (fun e => Nat.ne_of_lt hi (inj e).symm)⟩

/-- 任意具有互异标准数码的算术结构都有一个初等等价的可数非标准模型。 -/
theorem countable_nonstandard_m {M : Structure.{0,0,0,u} σ} (inj : Function.Injective (Numeral.value_l (ℳ := M))) :
    ∃ B : Structure.{0,0,0,0} σ, (∃ E : Nat → num_l B, Function.Surjective E) ∧
      (∀ φ : Sentence σ, φ.TrueIn B ↔ φ.TrueIn M) ∧ ∃ b : num_l B, ¬ Numeral.Std_d b := by
  obtain_dep ⟨B, enum, truth, b, hb⟩ := Types.realize_m M outside_d (finite_outside_m inj)
  exact ⟨B, enum, truth, b, fun ⟨n, en⟩ => (outside_sat_m B n b).mp (hb _ ⟨n, rfl⟩) en⟩

/-- 数码嵌入只使用 Robinson 算术。 -/
noncomputable def numeral_embed_l {B : Structure.{0,0,0,u} σ} (hQ : Theory.Models B Logic.Arithmetic.Q.theory_m) :
    Str_emb standard_m B where
  map | .num, n => Numeral.value_l n
  map_injective | .num => fun _ _ e => Numeral.injective_m hQ e
  relation_iff r := nomatch r
  function_eq
    | .zero, .nil | .succ, .cons _ .nil => rfl
    | .add, .cons n (.cons m .nil) => (Numeral.add_m hQ n m).symm
    | .mul, .cons n (.cons m .nil) => (Numeral.mul_m hQ n m).symm

/-- 标准自然数初等嵌入一个可数 PA 模型，其中有一个元素超过所有标准数码。 -/
theorem true_arithmetic_model_m :
    ∃ (B : Structure.{0,0,0,0} σ) (hB : Theory.Models B Logic.Arithmetic.PA.theory_m),
      (∃ E : Nat → num_l B, Function.Surjective E) ∧ (numeral_embed_l (q_models_m hB)).Elementary_m ∧
      ∃ b : num_l B, ∀ n, lt_l (Numeral.value_l n) b := by
  obtain_dep ⟨B, enum, truth, b, nb⟩ := countable_nonstandard_m (M := standard_m)
    (fun _ _ e => Numeral.injective_m Arithmetic.q_models_m e)
  have hB : Theory.Models B Logic.Arithmetic.PA.theory_m := fun φ h => (truth φ).mpr (pa_models_m φ h)
  refine_pack ⟨B, hB, enum, ?_, b, Numeral.lt_nonstd_m hB nb⟩
  have names (s : sort_m) (n : standard_m.Carrier s) : ∃ t : OpenTerm σ [] s, t.eval Env.empty = n := by
    cases s
    exact ⟨numeral_m n, numeral_eval_m Env.empty n⟩
  intro Γ Δ φ η
  exact ((numeral_embed_l (q_models_m hB)).elementary_iff_sentences_m names).mpr (fun θ => (truth θ).symm) φ η

end YesMetaZFC.Model.Arithmetic.PA
