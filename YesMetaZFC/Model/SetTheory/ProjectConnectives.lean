import YesMetaZFC.Model.SetTheory.Theory
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
open scoped YesMetaZFC.Tactic.Slim

/-! # 原闭句的合取与等价

闭句可以在任一空绑定环境中求值，因此可以先组合句子的公式，
再分别读回模型中的两个满足断言。
-/
namespace YesMetaZFC.SetTheory.Definitional.Project.Sentence
universe u
variable {M : SetTheory.Structure.{u}}

theoremₛ sat_at_l (s : Project.Sentence) (ρ : Env M 0) :
    Formula.satisfies ρ s.formula ↔ M.SatisfiesSentence s := by
  rw [SetTheory.Structure.satisfiesSentence_iff]
  have h (f) := Formula.closed_env_l s.formula s.freeClosed
    (ρ := ρ) (η := ⟨Fin.elim0,f⟩) (funext fun i => Fin.elim0 i)
  exact ⟨fun t f => (h f).mp t,fun t => (h ρ.free).mpr (t ρ.free)⟩

def conj (p q : Project.Sentence) : Project.Sentence :=
  ofFormula (.conj p.formula q.formula) ⟨p.freeClosed,q.freeClosed⟩

def equiv (p q : Project.Sentence) : Project.Sentence :=
  ofFormula (.iff p.formula q.formula) ⟨p.freeClosed,q.freeClosed⟩

theoremₛ conj_sat_l (p q : Project.Sentence) :
    M.SatisfiesSentence (conj p q) ↔ M.SatisfiesSentence p ∧ M.SatisfiesSentence q := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  exact (sat_at_l _ ρ).symm.trans ((Formula.satisfies_conj_iff ρ _ _).trans
    (and_congr (sat_at_l p ρ) (sat_at_l q ρ)))

theoremₛ equiv_sat_l (p q : Project.Sentence) :
    M.SatisfiesSentence (equiv p q) ↔ (M.SatisfiesSentence p ↔ M.SatisfiesSentence q) := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  exact (sat_at_l _ ρ).symm.trans ((Formula.satisfies_iff_iff ρ _ _).trans
    (iff_congr (sat_at_l p ρ) (sat_at_l q ρ)))

end YesMetaZFC.SetTheory.Definitional.Project.Sentence
