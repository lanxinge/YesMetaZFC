import YesMetaZFC.Model.Arithmetic.RCA0.SeparationPath
import YesMetaZFC.Logic.Arithmetic.RCA0.Separation

/-! # 弱 König 引理与对象语言 Σ⁰₁ 分离的 ω 模型等价

语法上的两个 Σ⁰₁ 定义可用同一有限并 oracle 枚举。反向将任意相对可枚举
断言编成一个数参数和一个集参数的 Σ⁰₁ 公式，从而可直接使用对象语言的分离模式。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num

theorem separate_sat_m {ℳ : Structure.{0,0,0,u} τ} {Δ : SortContext τ} (φ ψ : OpenFormula τ (N :: Δ))
    (η : Env ℳ [] Δ) : (Separation.separate_m φ ψ).satisfies η ↔
    ((∀ n : Z2.num_l ℳ, φ.satisfies (η.pushFree n) → ¬ψ.satisfies (η.pushFree n)) →
      ∃ A : Z2.set_l ℳ, ∀ n : Z2.num_l ℳ, (φ.satisfies (η.pushFree n) → Z2.mem_l n A) ∧
        (ψ.satisfies (η.pushFree n) → ¬Z2.mem_l n A)) := by
  simp only [Separation.separate_m, Formula.satisfies, Formula.satisfies_forallFreeTop,
    Formula.satisfies_existsFreeTop, Z2.insert_sat_m]
  rfl

variable {F : (Nat → Bool) → Prop}

/-- 两种分离表述允许任意有限的数、集混合参数。 -/
theorem omega_separation_iff_m (hF : ∃ X, F X) : Theory.Models (omega_l hF) Separation.theory_m ↔
    Ideal_d F ∧ Separates_d F := by
  constructor
  · intro h
    refine ⟨(omega_rca_iff_m hF).mp (fun θ hθ => h θ (.base hθ)), ?_⟩
    intro X hx P Q hP hQ disj
    obtain_dep ⟨φ, hp, eφ⟩ := ce_sigma_m hP
    obtain_dep ⟨ψ, hq, eψ⟩ := ce_sigma_m hQ
    let B : Z2.set_l (omega_l hF) := ⟨fun i => X i = true, (family_real_m X).mpr hx⟩
    let η := (Env.empty (M := omega_l hF)).pushFree B
    have ep := eφ (hC := family_nonempty_m hF) B (fun _ => Iff.rfl)
    have eq := eψ (hC := family_nonempty_m hF) B (fun _ => Iff.rfl)
    have rule := (Automation.ModelClosure.forall_close_iff _).mp (h _ (.separate φ ψ hp hq)) η
    obtain ⟨A, hA⟩ := (separate_sat_m _ _ _).mp rule (fun n a b => disj n ((ep n).mp a) ((eq n).mp b))
    obtain_dep ⟨D, hd, eD⟩ := A.property
    refine ⟨D, hd, fun n s => (eD n).mp ((hA n).1 ((ep n).mpr s)), fun n s => ?_⟩
    cases e : D n with
    | false => rfl
    | true => exact ((hA n).2 ((eq n).mpr s) ((eD n).mpr e)).elim
  · rintro ⟨hI, sep⟩ θ (h | ⟨φ, ψ, hp, hq⟩)
    · exact ideal_models_m hI θ h
    · apply (Automation.ModelClosure.forall_close_iff _).mpr
      intro η
      apply (separate_sat_m φ ψ η).mpr
      intro disj
      obtain_dep ⟨X, hx, cert⟩ := OracleEnv.prefix_parameters_m (hC := family_nonempty_m hF) hI (fun _ h => h) η
      obtain_dep ⟨D, hd, yes, no⟩ := sep X hx _ _ (cert hp) (cert hq) disj
      refine ⟨⟨fun i => D i = true, (family_real_m D).mpr hd⟩, fun n => ⟨yes n, fun s t => ?_⟩⟩
      change D n = true at t
      rw [no n s] at t
      cases t

/-- 无需可数性或理想闭包假设，两个对象理论在所有标准数域实数族上具有相同模型。 -/
theorem omega_wkl_scheme_iff_m (hF : ∃ X, F X) :
    Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ↔ Theory.Models (omega_l hF) Separation.theory_m := by
  rw [omega_wkl_iff_m, omega_separation_iff_m]
  exact ⟨fun h => ⟨h.toIdeal_d, SeparatorTree.separates_m h⟩, fun ⟨h, e⟩ => SeparationPath.scott_m h e⟩

end YesMetaZFC.Model.Arithmetic.RCA0
