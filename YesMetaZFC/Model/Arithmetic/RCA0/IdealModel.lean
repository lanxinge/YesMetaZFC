import YesMetaZFC.Logic.Arithmetic.Recursive.OraclePredicates
import YesMetaZFC.Model.Arithmetic.RCA0.Bounded
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Arithmetic.RCA0.OmegaInduction

section _merged_0_OracleEnvironment
/-! # 具有有限混合参数的算术赋值编码

数值项可以随输入原始递归变化。集参数由一个共同的 oracle 读取；进入数量词时，
把新数值和旧输入配对。这同时服务于有界判定、可枚举性和算术理解。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.OracleEnv
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num

variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC

noncomputable def Value_d (X : Nat → Bool) : (s : Logic.Arithmetic.Z2.sort_m) → (Nat → (𝒩).Carrier s) → Prop
  | .num, f => primitive_l f
  | .set, f => ∃ Y, Prim X (bit_l Y) ∧ ∀ i n, (f i).val n ↔ Y n = true

variable {X : Nat → Bool}

private theorem pre_m {s} {f : Nat → (𝒩).Carrier s} (h : Value_d X s f)
    {g : Nat → Nat} (hg : primitive_l g) : Value_d X s (fun i => f (g i)) := by
  cases s with
  | num => exact primitive_l.comp h hg
  | set => obtain_dep ⟨Y, hY, e⟩ := h; exact ⟨Y, hY, fun i => e (g i)⟩

private theorem transport_m {Y : Nat → Bool} {s} {f : Nat → (𝒩).Carrier s}
    (h : Value_d Y s f) (hy : Prim X (bit_l Y)) : Value_d X s f := by
  cases s with
  | num => exact h
  | set => obtain_dep ⟨Z, hZ, e⟩ := h; exact ⟨Z, hZ.transport_m hy, e⟩

variable {Γ Δ : SortContext τ}

noncomputable def Env_d (X : Nat → Bool) (η : Nat → Env 𝒩 Γ Δ) : Prop :=
  (∀ {s} (v : Variable Γ s), Value_d X s (fun i => (η i).boundVal v)) ∧
  (∀ {s} (v : Variable Δ s), Value_d X s (fun i => (η i).freeVal v))

noncomputable def push_l (η : Nat → Env 𝒩 Γ Δ) (z : Nat) : Env 𝒩 (N :: Γ) Δ :=
  (η (fst_l z)).pushBound (show (𝒩).Carrier N from snd_l z)

theorem push_m {η : Nat → Env 𝒩 Γ Δ} (h : Env_d X η) : Env_d X (push_l η) := by
  constructor
  · intro s v
    cases v with
    | here => exact primitive_l.right
    | there v => exact pre_m (h.1 v) primitive_l.left
  · intro s v; exact pre_m (h.2 v) primitive_l.left

theorem term_rec_m (η : Nat → Env 𝒩 Γ Δ) (h : Env_d X η) :
    ∀ {s} (t : Term τ Γ Δ s), Value_d X s (fun i => t.eval (η i))
  | _, .bvar v => h.1 v
  | _, .fvar v => h.2 v
  | _, .app Logic.Arithmetic.func_m.zero .nil => primitive_l.const_m 0
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => primitive_l.next_m (term_rec_m η h t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons v .nil)) => primitive_l.add_m (term_rec_m η h t) (term_rec_m η h v)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons v .nil)) => primitive_l.mul_m (term_rec_m η h t) (term_rec_m η h v)

theorem bounded_rec_m {φ : Formula τ Γ Δ} (h : Bounded_m φ)
    (η : Nat → Env 𝒩 Γ Δ) (hv : Env_d X η) : Test_d X (fun i => φ.satisfies (η i)) := by
  induction h with
  | falsum => exact Test_d.const_m False
  | truth => exact Test_d.const_m True
  | eq s t => exact Test_d.eq_m (term_rec_m η hv s) (term_rec_m η hv t)
  | lt s t =>
    exact (Test_d.lt_m (term_rec_m η hv s) (term_rec_m η hv t)).congr_m
      (fun i => (lt_sat_nat_m (η i) s t).symm)
  | le s t =>
    apply (Test_d.lt_m (term_rec_m η hv t) (term_rec_m η hv s)).not_m.congr_m
    intro i
    exact Nat.not_lt.trans ((Z2.le_sat_m (η i) s t).trans (le_nat_m (C := C) (hC := hC) _ _)).symm
  | mem t A =>
    obtain_dep ⟨Y, hY, e⟩ := term_rec_m η hv A
    refine ⟨_, hY.comp (.pure (term_rec_m η hv t)), fun i => ?_⟩
    change (A.eval (η i)).val _ ↔ bit_l Y _ = 1
    exact (e i (t.eval (η i))).trans (by simp [bit_l])
  | neg _ ih => exact (ih η hv).not_m
  | conj _ _ hp hq => exact (hp η hv).and_m (hq η hv)
  | disj _ _ hp hq => exact (hp η hv).or_m (hq η hv)
  | imp _ _ hp hq => exact (hp η hv).imp_m (hq η hv)
  | iff _ _ hp hq => exact (hp η hv).iff_m (hq η hv)
  | all t _ ih =>
    apply ((ih (push_l η) (push_m hv)).all_m (term_rec_m η hv t)).congr_m
    intro i
    simp only [all_lt_sat_m, push_l, fst_pair_l, snd_pair_l]
    rfl
  | ex t _ ih =>
    apply ((ih (push_l η) (push_m hv)).ex_m (term_rec_m η hv t)).congr_m
    intro i
    simp only [ex_lt_sat_m, push_l, fst_pair_l, snd_pair_l]
    rfl

private theorem prefix_ce_m {q : Bool} {φ : Formula τ Γ Δ} (h : Prefix_m q φ)
    (η : Nat → Env 𝒩 Γ Δ) (hv : Env_d X η) :
    Ce_d X (fun i => if q then φ.satisfies (η i) else ¬ φ.satisfies (η i)) := by
  induction h with
  | @bounded _ _ q φ h =>
    cases q
    · exact (bounded_rec_m h η hv).not_m.ce_m
    · exact (bounded_rec_m h η hv).ce_m
  | ex _ ih =>
    apply (ih (push_l η) (push_m hv)).ex_m.congr_m
    intro i
    simp [push_l, Formula.satisfies]
    rfl
  | all _ ih =>
    apply (ih (push_l η) (push_m hv)).ex_m.congr_m
    intro i
    simp [push_l, Formula.satisfies, Classical.not_forall]
    rfl

private theorem params_m {S : (Nat → Bool) → Prop} (hs : Ideal_d S)
    (inc : ∀ P, C P → Family_d S P) {Δ : SortContext τ} (v : Assignment 𝒩 Δ) :
    ∃ X, S X ∧ ∀ {s} (i : Variable Δ s), Value_d X s (fun _ => v i) := by
  induction Δ with
  | nil =>
    obtain_dep ⟨Y, hY⟩ := hs.inhabited_m
    exact ⟨Y, hY, fun i => nomatch i⟩
  | cons s Δ ih =>
    obtain_dep ⟨Y, hY, e⟩ := ih (fun i => v (.there i))
    cases s with
    | num =>
      refine ⟨Y, hY, ?_⟩
      intro t i
      cases i with
      | here => exact primitive_l.const_m _
      | there i => exact e i
    | set =>
      obtain_dep ⟨Z, hZ, ez⟩ := inc _ (v .here).property
      refine ⟨join_l Z Y, hs.join_m _ _ hZ hY, ?_⟩
      intro t i
      cases i with
      | here => exact ⟨Z, Prim.join_left_m Z Y, fun _ => ez⟩
      | there i => exact transport_m (e i) (Prim.join_right_m Z Y)

/-- 混合参数由一个 oracle 固定，另开的数变量可继续用作输入。 -/
theorem section_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (inc : ∀ P, C P → Family_d F P)
    (η : Env 𝒩 [] Δ) : ∃ X, F X ∧ Env_d X (fun n => η.pushFree (show Z2.num_l 𝒩 from n)) := by
  obtain_dep ⟨X, hx, fix⟩ := params_m hI inc η.freeVal
  refine ⟨X, hx, (fun v => nomatch v), ?_⟩
  intro s v
  cases v with
  | here => exact primitive_l.id_m
  | there v => exact fix v

/-- 固定所有混合参数后，全部 Σ⁰₁ 断言及 Π⁰₁ 断言的否定都相对同一个 oracle 可枚举。 -/
theorem prefix_parameters_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F)
    (inc : ∀ P, C P → Family_d F P) (η : Env 𝒩 [] Δ) :
    ∃ X, F X ∧ ∀ {q : Bool} {φ : OpenFormula τ (N :: Δ)}, Prefix_m q φ →
      Ce_d X (fun n => if q then φ.satisfies (η.pushFree (show Z2.num_l 𝒩 from n))
        else ¬φ.satisfies (η.pushFree (show Z2.num_l 𝒩 from n))) := by
  obtain_dep ⟨X, hx, hv⟩ := section_m hI inc η
  exact ⟨X, hx, fun h => prefix_ce_m h _ hv⟩

end YesMetaZFC.Model.Arithmetic.RCA0.OracleEnv
end _merged_0_OracleEnvironment

section _merged_1_IdealModel
/-! # 图灵理想给出 RCA₀ 的 ω 模型

有限个集参数通过偶奇交错编码成一个 oracle，有界矩阵相对于它可由原始递归测试判定。
Σ⁰₁ 定义及等价的 Π⁰₁ 定义提供正反两种证书，图灵向下封闭使得到的特征集属于原理想。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num

variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC

noncomputable abbrev omega_l {S : (Nat → Bool) → Prop} (h : ∃ X, S X) :=
  Z2.set_structure_l standard_m (Family_d S) (family_nonempty_m h)

noncomputable abbrev ideal_l {S : (Nat → Bool) → Prop} (h : Ideal_d S) := omega_l h.inhabited_m

noncomputable def real_set_l {F : (Nat → Bool) → Prop} (hF : ∃ Y, F Y) (X : Nat → Bool) (hx : F X) : Z2.set_l (omega_l hF) :=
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
    obtain_dep ⟨X, hx, cert⟩ := OracleEnv.prefix_parameters_m hs (fun p => (hc p).mp) η
    have pos : Ce_d X (fun n => φ.satisfies (ν n)) := cert hp
    have neg : Ce_d X (fun n => ¬ ψ.satisfies (ν n)) := cert hq
    apply (Z2.comprehension_sat_m φ η).mpr
    obtain_dep ⟨Y, hY, eq⟩ := characteristic_m pos (neg.congr_m (fun n => not_congr (e n).symm))
    exact ⟨⟨_, (hc _).mpr ⟨Y, hs.down_m X Y hx hY, eq⟩⟩, fun _ => Iff.rfl⟩

theorem ideal_models_m {S : (Nat → Bool) → Prop} (hs : Ideal_d S) :
    Theory.Models (ideal_l hs) theory_m := family_models_m hs (fun _ => Iff.rfl)

end YesMetaZFC.Model.Arithmetic.RCA0
end _merged_1_IdealModel
