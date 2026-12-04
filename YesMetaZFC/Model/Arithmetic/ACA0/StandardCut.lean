import YesMetaZFC.Model.Arithmetic.ACA0.GeneratedModel
import YesMetaZFC.Model.Arithmetic.Numeral

/-! # 全谓词扩张与非标准数域的标准截段

标准截段含零且对后继封闭。集合归纳一旦可以取这个集，就要求数域中每个元素
都是外部有限数码。反向在数码长度上归纳，即给出所有谓词的集合归纳。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Generated
open Logic FirstOrder
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {M : Structure.{0,0,0,u} σ} {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}

theorem cut_exhausts_m (ind : Logic.Arithmetic.Z2.set_induction_m.TrueIn (Z2.set_structure_l M C hC))
    (cut : C (Numeral.Std_d (ℳ := M))) : ∀ a : num_l M, Numeral.Std_d a := by
  let X : Z2.set_l (Z2.set_structure_l M C hC) := ⟨Numeral.Std_d, cut⟩
  rw [Formula.TrueIn, Logic.Arithmetic.Z2.set_induction_m, Formula.satisfies_forallFreeTop] at ind
  apply (Z2.induction_sat_m _ _).mp (ind X)
  exact ⟨⟨0, rfl⟩, fun _ ⟨k, e⟩ => ⟨k+1, congrArg succ_l e⟩⟩

/-- 即使只有 RCA₀，真正非标准的数域也不能把标准截段作为内部集合。 -/
theorem rca_excludes_cut_m (h : Theory.Models (Z2.set_structure_l M C hC) Logic.Arithmetic.RCA0.theory_m)
    (hn : ∃ a : num_l M, ¬ Numeral.Std_d a) : ¬ C (Numeral.Std_d (ℳ := M)) := by
  obtain ⟨a, ha⟩ := hn
  exact fun cut => ha (cut_exhausts_m (Logic.Arithmetic.RCA0.set_induction_derives_m.sound h Env.empty) cut a)

theorem full_induction_iff_m (M : Structure.{0,0,0,u} σ) :
    Logic.Arithmetic.Z2.set_induction_m.TrueIn (full_l M) ↔ ∀ a : num_l M, Numeral.Std_d a := by
  refine ⟨fun h => cut_exhausts_m h trivial, ?_⟩
  intro std
  rw [Formula.TrueIn, Logic.Arithmetic.Z2.set_induction_m, Formula.satisfies_forallFreeTop]
  intro X
  apply (Z2.induction_sat_m _ _).mpr
  intro step a
  obtain ⟨k, rfl⟩ := std a
  induction k with
  | zero => exact step.1
  | succ k ih => exact step.2 _ ih

/-- 给定 Robinson 的数公理，全谓词结构满足 Z₂ 恰好需要外部数码穷尽数域。 -/
theorem full_z2_iff_m (hQ : Theory.Models M Logic.Arithmetic.Q.theory_m) :
    Theory.Models (full_l M) Logic.Arithmetic.Z2.theory_m ↔ ∀ a : num_l M, Numeral.Std_d a := by
  refine ⟨fun h => (full_induction_iff_m M).mp (h _ .set_induction), ?_⟩
  intro std θ h
  cases h with
  | number k =>
    rw [← Logic.Arithmetic.PA.Translation.number_image_m]
    exact (Z2.set_image_true_m M _).mpr (hQ _ (.base k))
  | extensionality => exact fun _ _ eq => Subtype.ext (funext (fun n => propext (eq n)))
  | set_induction => exact (full_induction_iff_m M).mpr std
  | comprehension φ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    exact (Z2.comprehension_sat_m φ η).mpr
      ⟨⟨fun n => φ.satisfies (η.pushFree (show Z2.num_l (full_l M) from n)), trivial⟩, fun _ => Iff.rfl⟩

/-- 在给定数域上，每族指定谓词都能成为 ACA₀ 参数，当且仅当所有数都是标准数码。 -/
theorem all_seeds_iff_m (hQ : Theory.Models M Logic.Arithmetic.Q.theory_m) :
    (∀ A : (num_l M → Prop) → Prop, Theory.Models (structure_l M A) Logic.Arithmetic.ACA0.theory_m) ↔
      ∀ a : num_l M, Numeral.Std_d a := by
  constructor
  · intro all
    let A (P : num_l M → Prop) := P = Numeral.Std_d (ℳ := M)
    exact cut_exhausts_m (all A _ .set_induction) (Gen_d.seed (A := A) rfl)
  · intro std A
    have full := (full_z2_iff_m hQ).mpr std
    exact models_of_m (fun φ h => full φ (Logic.Arithmetic.ACA0.z2_extends_m h)) (fun _ _ => trivial)

end YesMetaZFC.Model.Arithmetic.ACA0.Generated
