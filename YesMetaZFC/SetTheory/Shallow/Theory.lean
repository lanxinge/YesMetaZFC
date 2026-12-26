import YesMetaZFC.SetTheory.Shallow.Basis
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! # 浅反射的对象理论范围

最高档要求一列强不可达基数，按模型内部的 ω 严格递增。这里定义相对理论，
不添加 Lean 公理，不假定这样的模型存在，也不用宿主的全体自然数代替内部 ω。
-/

namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project InnerModel
universe u

variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) in
set_predicate InaccSeq_d / inacc_seq_m () bound in M using I :=
  ⟪∃ ω F, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(F, ω) ∧
    ∀ i ∈ ω, ∀ κ, Formula.satisfies_orderedPairMem_iff(i, κ, F) →
      ω ∈ κ ∧ Formula.satisfies_isRegularCardinal_iff(κ) ∧
      Formula.satisfies_isStrongLimitCardinal_iff(κ)⟫

noncomputable def inacc_sentence_m : Sentence := Sentence.ofFormula inacc_seq_m inacc_seq_m_freeClosed

noncomputable def ceiling_m : SetTheory.Theory := Theory.insert inacc_sentence_m ZFC

theorem ceiling_iff_l {M : Structure.{u}} :
    M.Models ceiling_m ↔ ∃ h : M.Models ZFC, InaccSeq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l h))) := by
  constructor
  · intro e
    have h : M.Models ZFC := ⟨e.1, fun s hs => e.2 s (.inr hs)⟩
    obtain ⟨x⟩ := M.nonempty
    exact ⟨h, (inacc_seq_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l h))) h.1
      ⟨Fin.elim0, fun _ => x⟩).mp (e.2 _ (.inl rfl) (fun _ => x))⟩
  · rintro ⟨h,q⟩
    refine ⟨h.1, ?_⟩
    rintro s (rfl | hs)
    · exact fun ρ => (inacc_seq_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l h))) h.1
        ⟨Fin.elim0, ρ⟩).mpr q
    exact h.2 s hs

def pairTheory_m : SetTheory.Theory :=
  Theory.insert Axioms.pairing (Theory.singleton Axioms.extensionality)

theorem pair_exists_l {M : Structure.{u}} (e : M.Models pairTheory_m) (x y : M.Domain) :
    ∃ p, Pair_d M p x y := by
  obtain ⟨p, hp⟩ := (Axioms.satisfies_pairing_iff (fun _ => x)).mp
    (e.2 _ (.inl rfl) (fun _ => x)) x y
  refine ⟨p, fun z => (hp z).trans ⟨?_, ?_⟩⟩
  · exact Or.imp (e.1.eq_of_same_members z x) (e.1.eq_of_same_members z y)
  · rintro (rfl | rfl)
    · exact Or.inl fun _ => Iff.rfl
    · exact Or.inr fun _ => Iff.rfl

theorem singleton_exists_l {M : Structure.{u}} (e : M.Models pairTheory_m) (x : M.Domain) :
    ∃ p, M.IsSingletonOf p x := by
  obtain ⟨p, hp⟩ := pair_exists_l e x x
  exact ⟨p, fun z => (hp z).trans ⟨fun h => h.elim id id, Or.inl⟩⟩

namespace Basis

noncomputable def theory_m : Basis → SetTheory.Theory
  | .ext => Theory.singleton Axioms.extensionality
  | .pair => pairTheory_m
  | .kp => KP
  | .zf => ZF
  | .zfc => ZFC
  | .inaccOmega => ceiling_m

theorem extensionality_l (b : Basis) : b.theory_m Axioms.extensionality := by
  cases b with
  | ext => exact rfl
  | pair => exact Or.inr rfl
  | kp => exact KP.Axiom.extensionality
  | zf => exact ZF.Axiom.extensionality
  | zfc => exact ZFC.Axiom.zf .extensionality
  | inaccOmega => exact Or.inr (ZFC.Axiom.zf .extensionality)

private theorem zfc_l {b : Basis} {M : Structure.{u}} (h : zfc.level ≤ b.level)
    (m : M.Models b.theory_m) : M.Models ZFC := by
  cases b with
  | zfc => exact m
  | inaccOmega => exact ⟨m.1, fun s hs => m.2 s (.inr hs)⟩
  | _ => contradiction

private theorem zf_l {b : Basis} {M : Structure.{u}} (h : zf.level ≤ b.level)
    (m : M.Models b.theory_m) : M.Models ZF := by
  by_cases eq : b = zf
  · subst b; exact m
  apply ZFC.models_zf_l
  exact zfc_l (by cases b <;> first | contradiction | decide) m

private theorem kp_l {b : Basis} {M : Structure.{u}} (h : kp.level ≤ b.level)
    (m : M.Models b.theory_m) : M.Models KP := by
  by_cases eq : b = kp
  · subst b; exact m
  exact ZF.modelsKP (zf_l (by cases b <;> first | contradiction | decide) m)

/-- 包括 KP 在内，各档按模型继承，避免把 KP 的有界模式误当作 ZF 的字面公理子集。 -/
theorem models_l (a b : Basis) {M : Structure.{u}} (h : a.level ≤ b.level)
    (m : M.Models b.theory_m) : M.Models a.theory_m := by
  cases a with
  | ext =>
    refine ⟨m.1, fun s (eq : s = Axioms.extensionality) => ?_⟩
    exact eq.symm ▸ m.2 _ b.extensionality_l
  | pair =>
    by_cases eq : b = pair
    · subst b; exact m
    have k := kp_l (b := b) (by cases b <;> first | contradiction | decide) m
    refine ⟨k.1, ?_⟩
    rintro s (rfl | hs)
    · exact k.2 _ .pairing
    · exact (show s = Axioms.extensionality from hs).symm ▸ k.2 _ .extensionality
  | kp => exact kp_l h m
  | zf => exact zf_l h m
  | zfc => exact zfc_l h m
  | inaccOmega =>
    have eq : b = inaccOmega := by cases b <;> first | contradiction | rfl
    subst b
    exact m

theorem derives_m (b : Basis) {s : Sentence} (valid : SemanticallyEntails.{0} b.theory_m s) :
    Definitional.Project.Derives b.theory_m s :=
  FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_, b.extensionality_l, rfl⟩) valid

theorem lift_m (a b : Basis) {s : Sentence} (le : a.level ≤ b.level)
    (valid : SemanticallyEntails.{0} a.theory_m s) :
    Definitional.Project.Derives b.theory_m s :=
  derives_m b fun M h => valid M (models_l a b le h)

theorem ceiling_derives_m (b : Basis) {s : Sentence} (valid : SemanticallyEntails.{0} b.theory_m s) :
    Definitional.Project.Derives ceiling_m s :=
  lift_m b .inaccOmega (by cases b <;> decide) valid

end Basis
end YesMetaZFC.SetTheory.Shallow
