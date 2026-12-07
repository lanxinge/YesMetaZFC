import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification
import YesMetaZFC.Logic.Arithmetic.Recursive.ArithmeticClosure
import YesMetaZFC.Model.Arithmetic.ACA0.Rules

/-! # ACA₀ 的 ω 模型恰为对图灵跳跃封闭的图灵理想

从算术理解读取相对可枚举谓词的特征集。反向按实际公式结构归纳，
布尔联结词合并有限参数，每次存在数量词对已编码的谓词作一次可枚举投影。
集参数相等在固定参数后有常值真值。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.Recursive.Oracle
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive RCA0 OracleEnv
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC
variable {F : (Nat → Bool) → Prop} {X : Nat → Bool}

private theorem equality_test_m {s : Logic.Arithmetic.Z2.sort_m} (t u : Term τ Γ Δ s)
    (ν : Nat → Env 𝒩 Γ Δ) (hv : Env_d X ν) : Test_d X (fun i => t.eval (ν i) = u.eval (ν i)) := by
  cases s with
  | num => exact Test_d.eq_m (term_rec_m ν hv t) (term_rec_m ν hv u)
  | set =>
    have fixed (v : Term τ Γ Δ S) (i : Nat) : v.eval (ν i) = v.eval (ν 0) := by
      obtain_dep ⟨Y, _, ey⟩ := term_rec_m ν hv v
      exact Subtype.ext (funext (fun n => propext ((ey i n).trans (ey 0 n).symm)))
    exact (Test_d.const_m (t.eval (ν 0) = u.eval (ν 0))).congr_m (fun i => by rw [fixed t i, fixed u i])

private theorem arith_family_m (hI : Ideal_d F) (closed : EnumClosed_d F) (hx : F X) {Γ Δ : SortContext τ}
    (φ : Formula τ Γ Δ) (h : arith_m φ) (ν : Nat → Env 𝒩 Γ Δ) (hv : Env_d X ν) :
    Family_d F (fun i => φ.satisfies (ν i)) := by
  match φ, h with
  | .falsum, _ => exact (Test_d.const_m False).real_m hI hx
  | .truth, _ => exact (Test_d.const_m True).real_m hI hx
  | .equal t u, _ => exact (equality_test_m t u ν hv).real_m hI hx
  | .rel .mem (.cons t (.cons A .nil)), _ => exact (bounded_rec_m (.mem t A) ν hv).real_m hI hx
  | .neg p, hp => exact Family_d.not_m hI (arith_family_m hI closed hx p hp ν hv)
  | .conj p q, hp =>
    exact Family_d.binary_m hI (arith_family_m hI closed hx p (Bool.and_eq_true_iff.mp hp).1 ν hv)
      (arith_family_m hI closed hx q (Bool.and_eq_true_iff.mp hp).2 ν hv) Test_d.and_m
  | .disj p q, hp =>
    exact Family_d.binary_m hI (arith_family_m hI closed hx p (Bool.and_eq_true_iff.mp hp).1 ν hv)
      (arith_family_m hI closed hx q (Bool.and_eq_true_iff.mp hp).2 ν hv) Test_d.or_m
  | .imp p q, hp =>
    exact Family_d.binary_m hI (arith_family_m hI closed hx p (Bool.and_eq_true_iff.mp hp).1 ν hv)
      (arith_family_m hI closed hx q (Bool.and_eq_true_iff.mp hp).2 ν hv) Test_d.imp_m
  | .iff p q, hp =>
    exact Family_d.binary_m hI (arith_family_m hI closed hx p (Bool.and_eq_true_iff.mp hp).1 ν hv)
      (arith_family_m hI closed hx q (Bool.and_eq_true_iff.mp hp).2 ν hv) Test_d.iff_m
  | .existsE .num p, hp =>
    apply (Family_d.ex_m closed (arith_family_m hI closed hx p hp (push_l ν) (push_m hv))).congr_m
    intro i; simp only [push_l, fst_pair_l, snd_pair_l, Formula.satisfies]; rfl
  | .forallE .num p, hp =>
    have ep := arith_family_m hI closed hx p hp (push_l ν) (push_m hv)
    apply (Family_d.not_m hI (Family_d.ex_m closed (Family_d.not_m hI ep))).congr_m
    intro i; simp only [push_l, fst_pair_l, snd_pair_l, Formula.satisfies, not_exists, Classical.not_not]; rfl
  | .forallE .set _, h | .existsE .set _, h => exact nomatch h

theorem omega_aca_iff_enum_m (hF : ∃ X, F X) : Theory.Models (omega_l hF) theory_m ↔
    (∀ X Y, F X → F Y → F (join_l X Y)) ∧ EnumClosed_d F := by
  constructor
  · intro hA
    have hI := (omega_rca_iff_m hF).mp (models_rca_m hA)
    refine ⟨hI.join_m, ?_⟩
    intro X hx P hp
    obtain_dep ⟨φ, hφ, eφ⟩ := ce_sigma_m hp
    let A : Z2.set_l (omega_l hF) := ⟨fun i => X i = true, (family_real_m X).mpr hx⟩
    obtain_dep ⟨Y, ey⟩ := collect_m hA φ hφ.arith ((Env.empty (M := omega_l hF)).pushFree A)
    exact Y.property.congr_m (fun i => (ey i).trans (eφ A (fun _ => Iff.rfl) i))
  · rintro ⟨join, closed⟩
    have hI := closed.ideal_m hF join
    have hR := ideal_models_m hI
    intro θ h
    cases h with
    | number k => exact hR _ (.number k)
    | extensionality => exact hR _ .extensionality
    | set_induction =>
      rw [Formula.TrueIn, Logic.Arithmetic.Z2.set_induction_m, Formula.satisfies_forallFreeTop]
      intro A
      apply (Z2.induction_sat_m _ _).mpr
      intro h n
      exact Nat.rec h.1 h.2 n
    | comprehension φ hφ =>
      apply (Automation.ModelClosure.forall_close_iff _).mpr
      intro η
      obtain_dep ⟨X, hx, hv⟩ := section_m (hC := family_nonempty_m hF) hI (fun _ h => h) η
      apply (Z2.comprehension_sat_m φ η).mpr
      exact ⟨⟨_, arith_family_m hI closed hx φ hφ _ hv⟩, fun _ => Iff.rfl⟩

/-- 任意非空实数族上的模型分类，不要求可数性。 -/
theorem omega_aca_iff_jump_m (hF : ∃ X, F X) : Theory.Models (omega_l hF) theory_m ↔
    Ideal_d F ∧ JumpClosed_d F := by
  rw [omega_aca_iff_enum_m]
  constructor
  · rintro ⟨join, e⟩
    have hI := e.ideal_m hF join
    exact ⟨hI, (enum_jump_iff_m hI.down_m).mp e⟩
  · rintro ⟨hI, e⟩
    exact ⟨hI.join_m, (enum_jump_iff_m hI.down_m).mpr e⟩

end YesMetaZFC.Model.Arithmetic.ACA0
