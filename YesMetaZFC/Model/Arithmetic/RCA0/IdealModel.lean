import YesMetaZFC.Model.Arithmetic.RCA0.OracleEnvironment
import YesMetaZFC.Model.Arithmetic.RCA0.OmegaInduction

/-! # 图灵理想给出 RCA₀ 的 ω 模型

有限个集参数通过偶奇交错编码成一个 oracle，有界矩阵相对于它可由原始递归测试判定。
Σ⁰₁ 定义及等价的 Π⁰₁ 定义提供正反两种证书，图灵向下封闭使得到的特征集属于原理想。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num

variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local notation "𝒩" => Z2.set_structure_l standard_m C hC

abbrev omega_l {S : (Nat → Bool) → Prop} (h : ∃ X, S X) :=
  Z2.set_structure_l standard_m (Family_d S) (family_nonempty_m h)

abbrev ideal_l {S : (Nat → Bool) → Prop} (h : Ideal_d S) := omega_l h.inhabited_m

def real_set_l {F : (Nat → Bool) → Prop} (hF : ∃ Y, F Y) (X : Nat → Bool) (hx : F X) : Z2.set_l (omega_l hF) :=
  ⟨fun i => X i=true, (family_real_m X).mpr hx⟩

/-- 同一数集可以用外延谓词或布尔实数表示。两个方向只在命题中读取其表示。 -/
theorem family_models_m {S : (Nat → Bool) → Prop} (hs : Ideal_d S)
    (hc : ∀ P, C P ↔ Family_d S P) : Theory.Models 𝒩 theory_m := by
  intro θ h
  cases h with
  | number k => exact omega_induction_m C hC _ (.number k)
  | extensionality =>
    intro X Y e
    exact Subtype.ext (funext (fun n => propext (e n)))
  | induction φ hp => exact omega_induction_m C hC _ (.induction φ hp)
  | comprehension φ ψ hp hq =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η he
    have e := (Formula.satisfies_forallFreeTop η (Formula.iff φ ψ)).mp he
    let ν (n : Nat) := η.pushFree (show (𝒩).Carrier N from n)
    obtain ⟨X, hx, cert⟩ := OracleEnv.prefix_parameters_m hs (fun p => (hc p).mp) η
    have pos : Ce_d X (fun n => φ.satisfies (ν n)) := cert hp
    have neg : Ce_d X (fun n => ¬ ψ.satisfies (ν n)) := cert hq
    apply (Z2.comprehension_sat_m φ η).mpr
    obtain ⟨Y, hY, eq⟩ := characteristic_m pos (neg.congr_m (fun n => not_congr (e n).symm))
    exact ⟨⟨_, (hc _).mpr ⟨Y, hs.down_m X Y hx hY, eq⟩⟩, fun _ => Iff.rfl⟩

theorem ideal_models_m {S : (Nat → Bool) → Prop} (hs : Ideal_d S) :
    Theory.Models (ideal_l hs) theory_m := family_models_m hs (fun _ => Iff.rfl)

end YesMetaZFC.Model.Arithmetic.RCA0
