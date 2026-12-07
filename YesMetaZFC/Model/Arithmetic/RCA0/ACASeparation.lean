import YesMetaZFC.Model.Arithmetic.RCA0.BoundedScott
import YesMetaZFC.Model.Arithmetic.RCA0.WKLSeparation
import YesMetaZFC.Model.Arithmetic.ACA0.InjectionRange
import YesMetaZFC.Model.Arithmetic.PA.Scott.Cover

/-! # ACA₀ 严格强于 WKL₀

可数 Scott 集可以遗漏可计算空集的跳跃。其 ω 模型满足 WKL₀，却不能为每个
注入自然数的全函数取得值域。可定义集扩张给出正侧模型，由可靠性得到同一闭句
在 WKL₀ 上的两侧独立。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle PA.Scott
set_option autoImplicit false

/-- 每个实数都属于某个遗漏其跳跃的可数 Scott 集。 -/
theorem wkl_omits_jump_m (X : Nat → Bool) :
    ∃ F, Scott_d F ∧ countable_d F ∧ F X ∧ ¬Family_d F (Jump.jump_d X) := by
  by_cases existsJ : ∃ J : Nat → Bool, ∀ i, Jump.jump_d X i ↔ J i=true
  · obtain ⟨J, eJ⟩ := existsJ
    obtain_dep ⟨F, hS, count, hx, upper⟩ := bounded_scott_m eJ
    refine ⟨F, hS, count, hx, ?_⟩
    rintro ⟨K, hk, eK⟩
    have same : K=J := funext (fun i => Bool.eq_iff_iff.mpr ((eK i).symm.trans (eJ i)))
    exact omits_bound_m hS upper (same ▸ hk)
  · obtain_dep ⟨F, hS, count, cover⟩ := countable_cover_m (fun _ => X)
    exact ⟨F, hS, count, cover 0, fun ⟨J, _, e⟩ => existsJ ⟨J, e⟩⟩

theorem wkl_not_aca_m (X : Nat → Bool) : ∃ (F : (Nat → Bool) → Prop) (hF : ∃ Y, F Y), countable_d F ∧ F X ∧
    Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ∧
    ¬Theory.Models (omega_l hF) Logic.Arithmetic.ACA0.theory_m := by
  obtain_dep ⟨F, hS, count, hx, miss⟩ := wkl_omits_jump_m X
  refine_pack ⟨F, hS.inhabited_m, count, hx, (omega_wkl_iff_m _).mpr hS, fun h => ?_⟩
  exact miss (((ACA0.omega_aca_iff_jump_m _).mp h).2 X hx)

/-- 可数的初始实数族可整体保留，同时使新模型不满足 ACA₀。 -/
theorem countable_strict_extension_m {F : (Nat → Bool) → Prop} (hc : countable_d F) :
    ∃ (G : (Nat → Bool) → Prop) (hG : ∃ Y, G Y), countable_d G ∧ (∀ X, F X → G X) ∧
      Theory.Models (omega_l hG) Logic.Arithmetic.WKL0.theory_m ∧ ¬Theory.Models (omega_l hG) Logic.Arithmetic.ACA0.theory_m := by
  obtain ⟨e, he⟩ := hc
  let R (k : Nat) := (e k).val
  let Z (i : Nat) := R (Logic.Arithmetic.PrimitiveRecursive.fst_l i) (Logic.Arithmetic.PrimitiveRecursive.snd_l i)
  obtain_dep ⟨G, hG, count, hz, hw, bad⟩ := wkl_not_aca_m Z
  have ideal := ((omega_wkl_iff_m hG).mp hw).toIdeal_d
  refine_pack ⟨G, hG, count, fun X hx => ?_, hw, bad⟩
  obtain ⟨k, ek⟩ := he ⟨X,hx⟩
  have same : R k = X := congrArg Subtype.val ek
  exact same ▸ ideal.down_m Z (R k) hz (Prim.row_m R k).rec_m

theorem range_independent_m :
    (¬Derives Logic.Arithmetic.WKL0.theory_m [] Logic.Arithmetic.ACA0.Range.range_m) ∧
    (¬Derives Logic.Arithmetic.WKL0.theory_m [] (.neg Logic.Arithmetic.ACA0.Range.range_m)) := by
  constructor
  · intro p
    obtain_dep ⟨_, _, _, _, hw, bad⟩ := wkl_not_aca_m (fun _ => false)
    apply bad
    exact ACA0.Range.models_iff_m.mp (Theory.models_insert.mpr
      ⟨p.sound hw Env.empty (by intro θ hθ; cases hθ), fun θ hθ => hw θ (.inr hθ)⟩)
  · intro p
    have ha := ACA0.models_m pa_models_m
    exact (p.sound (aca_models_wkl0_m ha) Env.empty (by intro θ hθ; cases hθ))
      (Logic.Arithmetic.ACA0.Range.derives_m.sound ha Env.empty)

end YesMetaZFC.Model.Arithmetic.RCA0
