import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode

/-! # 只允许指定参数与有限自然数的一级公式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f P i x n h F p v χ m B l : M.Domain}

variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)

/-- 指定参数 p 以外只允许一个内部有限的自然数集 P。
即使非标准程序产生了非标准自然数，仍能将 P 装入理论的低实参列。 -/
def Rz_form_d (ω p : M.Domain) {l : Nat} (Φ : (Fin l → M.Domain) → Prop) : Prop :=
  ∃ P, M.mem P X ∧ Finite_d I ω P ∧ M.MemberSubset P ω ∧
    ∃ χ : (Fin (l+2) → M.Domain) → Prop, Rp_form_d hs χ ∧
      ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ χ (Fin.cases P (Fin.cases p v)))

variable {hs} {m n : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}

theoremₛ Rz_form_d.congr_l (h : Rz_form_d hs ω p Φ)
    (eq : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Ψ v)) : Rz_form_d hs ω p Ψ := by
  haveₛ⟨P,Px,fin,sub,χ,form,read⟩ := h
  exact ⟨P,Px,fin,sub,χ,form,fun v inside => (eq v inside).symm.trans (read v inside)⟩

theoremₛ Rz_form_d.reindex_l (h : Rz_form_d hs ω p Φ) (f : Fin m → Fin n) :
    Rz_form_d hs ω p (l := n) (fun v => Φ (fun i => v (f i))) := by
  haveₛ⟨P,Px,fin,sub,χ,form,read⟩ := h
  let arg : Fin (m+2) → Fin (n+2) := Fin.cases 0 (Fin.cases 1 fun i => (f i).succ.succ)
  refine ⟨P,Px,fin,sub,_,(rp_closed_l hs).rename form arg,fun v inside => ?_⟩
  refine (read _ (fun i => inside (f i))).trans (iff_of_eq (congrArg χ ?_))
  exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theoremₛ Rz_form_d.exists_l {F : (Fin (m+1) → M.Domain) → Prop} (h : Rz_form_d hs ω p F) :
    Rz_form_d hs ω p (l := m) (fun v => ∃ x, M.mem x X ∧ F (Fin.cases x v)) := by
  haveₛ⟨P,Px,fin,sub,χ,form,read⟩ := h
  let arg : Fin (m+3) → Fin (m+3) :=
    Fin.cases 1 (Fin.cases 2 (Fin.cases 0 fun i => i.succ.succ.succ))
  have rules := rp_closed_l hs
  refine ⟨P,Px,fin,sub,_,rules.ex (rules.rename form arg),fun v inside =>
    exists_congr fun x => and_congr_right fun xx => ?_⟩
  refine (read _ (Fin.cases xx inside)).trans (iff_of_eq (congrArg χ ?_))
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theoremₛ Rp_form_d.fixed_l (Z : M.Models ZF) (hw : M.IsOmega ω)
    {model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X B R} (nat : M.MemberSubset ω X)
    (form : Rp_form_d model Φ) : Rz_form_d model ω p Φ := by
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  refine ⟨o,nat _ ow,ZF.finite_empty_l _ Z hw empty,fun _ h => (empty _ h).elim,
    _,(rp_closed_l model).rename form (fun i => i.succ.succ),fun v _ => ?_⟩
  exact iff_of_eq (congrArg Φ (funext fun _ => rfl))

end YesMetaZFC.SetTheory.InnerModel
