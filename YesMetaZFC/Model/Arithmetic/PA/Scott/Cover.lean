import YesMetaZFC.Model.Arithmetic.PA.TypeRealization
import YesMetaZFC.Model.Arithmetic.PA.Scott

/-! # 任意可数实数族都包含于一个可数 Scott 集

先用二进制类型把指定实数放进一个可数真实算术模型的标准系统。奇数位置
恒取一，保证实现该类型的数不可能是标准数码。用配对地址的一整行读取每个给定实数。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.NatPairing Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local_alias "σ" => Logic.Arithmetic.signature_m

private noncomputable def signed_bit_m (p : code_m) (Y : Nat → Bool) (i : Nat) : Types.Unary_m :=
  let φ := StdBit.bit_m p (numeral_m i) (.fvar .here)
  if Y i then φ else .neg φ

private theorem signed_sat_m {B : Structure.{0,0,0,0} σ} (hb : Theory.Models B Logic.Arithmetic.PA.theory_m)
    (p : code_m) (hp : ∀ i, eval_l p i = 2^i) (Y : Nat → Bool) (i : Nat) (a : num_l B) :
    (signed_bit_m p Y i).satisfies (Env.empty.pushFree a) ↔ (StdBit.bit_d a i ↔ Y i = true) := by
  have bit := StdBit.bit_sat_m hb p hp ((Env.empty (M := B)).pushFree a) (numeral_m i) (.fvar .here) i (Numeral.eval_m _ i)
  cases e : Y i <;> simp [signed_bit_m, e, Formula.satisfies, bit] <;> rfl

theorem true_model_contains_m (X : Nat → Bool) :
    ∃ (B : Structure.{0,0,0,0} σ) (_ : Theory.Models B Logic.Arithmetic.PA.theory_m),
      (∃ E : Nat → num_l B, Function.Surjective E) ∧ (∀ φ : Sentence σ, φ.TrueIn B ↔ φ.TrueIn standard_m) ∧
      (∃ a : num_l B, ¬ Numeral.Std_d a) ∧ ssy_d B X := by
  let Y := join_l X (fun _ => true)
  obtain ⟨p, hp⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m (primitive_l.pow_two_m primitive_l.id_m)
  let P (φ : Types.Unary_m) := ∃ i, φ = signed_bit_m p Y i
  have finite : Types.Finite_d standard_m P := by
    apply Types.finite_instances_m standard_m (signed_bit_m p Y)
    intro k
    obtain_dep ⟨v, _, digits⟩ := StdBit.pack_bits_m (fun i => Y i = true) k
    refine ⟨Numeral.value_l v, fun i hi => (signed_sat_m pa_models_m p (congrFun hp) Y i _).mpr ?_⟩
    exact (StdBit.numeral_bit_m pa_models_m v i).trans (digits i hi)
  obtain_dep ⟨B, enum, truth, a, ha⟩ := Types.realize_m standard_m P finite
  have hb : Theory.Models B Logic.Arithmetic.PA.theory_m := fun φ h => (truth φ).mpr (pa_models_m φ h)
  have bits (i : Nat) : StdBit.bit_d a i ↔ Y i = true := (signed_sat_m hb p (congrFun hp) Y i a).mp (ha _ ⟨i, rfl⟩)
  have nstd : ∃ b : num_l B, ¬Numeral.Std_d b := ⟨a, marked_nonstd_m hb bits⟩
  exact_pack ⟨B, hb, enum, truth, nstd, (ssy_scott_m hb nstd).down_m Y X ⟨a, bits⟩ (Prim.join_left_m _ _).rec_m⟩

theorem countable_cover_m (R : Nat → Nat → Bool) :
    ∃ F, Scott_d F ∧ countable_d F ∧ ∀ k, F (R k) := by
  let X (z : Nat) := R (fst_l z) (snd_l z)
  obtain_dep ⟨B, hb, enum, _, non, hx⟩ := true_model_contains_m X
  obtain ⟨hS, hc⟩ := (scott_iff_m (ssy_d B)).mpr ⟨B, hb, enum, non, fun _ => Iff.rfl⟩
  refine ⟨ssy_d B, hS, hc, fun k => hS.down_m X (R k) hx ?_⟩
  exact (Prim.row_m R k).rec_m

end YesMetaZFC.Model.Arithmetic.PA.Scott
