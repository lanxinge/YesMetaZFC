import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.PA
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Pure
import YesMetaZFC.Model.SetTheory.Nonstandard.NaturalJump
import YesMetaZFC.Model.Arithmetic.Numeral
import YesMetaZFC.Model.ZFC.Pure.PureArithmeticOrder

/-! # 算术次序、标准初段与同一个内部 ω -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open PureFinalArithmetic (mem w sum suc)
open PureFinalTransfer (E)
open PureSourceCoding (numeral)
open Arithmetic (num_l le_l lt_l)
open _root_.YesMetaZFC.SetTheory.Internal (ns_distance_l)
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
  Automation.RelationalTranslation.Expansion.model
universe u
variable {M : Structure.{0,0,0,u} ℒ}

theorem pure_le_m (h : Theory.Models M PureModel.theory)
    (a b : num_l (reduct_m (PureZFCModels.models h))) :
    le_l a b ↔ a = b ∨ PureModel.membership M a.val b.val := by
  let N := (E h).model
  let R := _root_.YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M
  let Z := PureModel.project_modelsZF h
  let I := PureKuratowskiProject.interpretation h
  have hw : R.IsOmega (w N) := by
    simpa only [← PureFinalArithmetic.omega_final h] using PureNaturalInduction.omega_project h
  have nat (x : omega_l N) : PureModel.membership M x.val (PureNaturalInduction.omega h) :=
    (congrArg (PureModel.membership M x.val) (PureFinalArithmetic.omega_final h)).mp
      ((PureFinalArithmetic.mem_final h x.val (w N)).mp x.property)
  have add (d : omega_l N) : R.IsOrdinalAddition I (sum N a.val d.val) a.val d.val :=
    (PureFinalArithmetic.add_final h a.val d.val).symm ▸
      PureArithmeticStage.arithmetic_correct h .addition (nat a) (nat d)
  have distance := ns_distance_l Z I hw (a := a.val) (b := b.val) b.property
  constructor
  · rintro ⟨d, t⟩
    have e : sum N a.val d.val = b.val := congrArg Subtype.val t
    have g := add d
    rw [e] at g
    rcases _root_.YesMetaZFC.SetTheory.ZF.ordinalAddition_left_eq_or_mem Z I g.right_isOrdinal g with t | t
    · exact Or.inl (Subtype.ext t)
    · exact Or.inr t
  · intro t
    have e : a.val = b.val ∨ R.mem a.val b.val := t.imp_left (congrArg Subtype.val)
    obtain_dep ⟨d, hd, g, _⟩ := distance.mp e
    obtain_dep ⟨_, _, uniq⟩ := _root_.YesMetaZFC.SetTheory.ZF.ordinalAddition_existsUnique
      Z I a.val g.right_isOrdinal
    exact ⟨⟨d, hd⟩, Subtype.ext ((uniq _ (add ⟨d, hd⟩)).trans (uniq _ g).symm)⟩

theorem pure_lt_m (h : Theory.Models M PureModel.theory)
    (a b : num_l (reduct_m (PureZFCModels.models h))) :
    lt_l a b ↔ PureModel.membership M a.val b.val := by
  have P := pure_models_pa_m h
  have ne : PureModel.membership M a.val b.val → a ≠ b := by
    intro t e
    subst b
    exact PureArithmeticOrder.lt_irrefl h
      ((congrArg (PureModel.membership M a.val) (PureFinalArithmetic.omega_final h)).mp
        ((PureFinalArithmetic.mem_final h a.val (w (E h).model)).mp a.property)) t
  constructor
  · intro t
    rcases (pure_le_m h a b).mp (Arithmetic.PA.lt_le_m (Arithmetic.PA.qf_models_m P) t) with rfl | m
    · exact (Arithmetic.PA.lt_irrefl_m (Arithmetic.PA.qf_models_m P) a t).elim
    · exact m
  · intro t
    exact (Arithmetic.PA.le_cases_m (Arithmetic.PA.qf_models_m P) ((pure_le_m h a b).mpr (.inr t))).resolve_left (ne t)

/-- 算术闭数码的底点就是原模型使用的同一个数码。 -/
theorem numeral_val_m {N : Structure.{0,0,0,u} Nonlogical.BasicSetTheory.signature}
    (h : Theory.Models N intrinsic_zfc_theory) (k : Nat) :
    (Arithmetic.Numeral.value_l (ℳ := reduct_m h) k).val = numeral N k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (suc N) ih

theorem pure_acc_iff_m (h : Theory.Models M PureModel.theory)
    (a : num_l (reduct_m (PureZFCModels.models h))) :
    Acc (PureModel.membership M) a.val ↔ ∃ k, a = Arithmetic.Numeral.value_l k := by
  rw [PureStandardCut.std_acc_iff_m h a.property]
  exact exists_congr fun k => by
    rw [← numeral_val_m (PureZFCModels.models h) k]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
