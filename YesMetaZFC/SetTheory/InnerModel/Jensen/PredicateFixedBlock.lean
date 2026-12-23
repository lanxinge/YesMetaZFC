import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjection

/-! # 通用单表公式的改名和量化
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X f g i x a b n z h D F v w χ m σ : M.Domain}

/-- 允许一次合法理论输入的公式。矩阵关系类可以带任意有限参数，也可限制为
指定参数与自然数。对解出的子表只要求逐个验证正确性。 -/
def Rdf_query_d (X D σ : M.Domain) (L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop)
    {n : Nat} (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  ∃ χ : (Fin (n+1) → M.Domain) → Prop, L χ ∧
    ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ ∃ w, Rg_input_d X D σ w ∧ χ (Fin.cases w v))

variable {L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_closed_d X L) {m n : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}

theoremₛ Rdf_query_d.congr_l (test : Rdf_query_d X D σ L Φ)
    (eq : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Ψ v)) : Rdf_query_d X D σ L Ψ := by
  haveₛ⟨_,ask,read⟩ := test
  exact ⟨_,ask,fun v inside => (eq v inside).symm.trans (read v inside)⟩

include rules

theoremₛ Rdf_query_d.rename_l (test : Rdf_query_d X D σ L Φ) (f : Fin m → Fin n) :
    Rdf_query_d X D σ L (n := n) (fun v => Φ (fun i => v (f i))) := by
  haveₛ⟨χ,ask,read⟩ := test
  let g : Fin (m+1) → Fin (n+1) := Fin.cases 0 fun i => (f i).succ
  refine ⟨_,rules.rename ask g,fun v inside => (read _ (fun i => inside (f i))).trans ?_⟩
  refine exists_congr fun w => and_congr_right fun _ => iff_of_eq (congrArg χ ?_)
  exact funext (Fin.cases rfl (fun _ => rfl))

theoremₛ Rdf_query_d.ex_l {F : (Fin (m+1) → M.Domain) → Prop} (h : Rdf_query_d X D σ L F) :
    Rdf_query_d X D σ L (n := m) (fun v => ∃ x, M.mem x X ∧ F (Fin.cases x v)) := by
  haveₛ⟨χ,test,read⟩ := h
  let g : Fin (m+2) → Fin (m+2) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
  refine ⟨_,rules.ex (rules.rename test g),fun v inside => ?_⟩
  have eq (x w : M.Domain) : (fun i => (Fin.cases x (Fin.cases w v) : Fin (m+2) → M.Domain) (g i)) =
      Fin.cases w (Fin.cases x v) := funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  constructor
  · rintro ⟨x,xx,ok⟩
    haveₛ⟨w,input,hit⟩ := (read _ (Fin.cases xx inside)).mp ok
    exact ⟨w,input,x,xx,(congrArg χ (eq x w)).symm ▸ hit⟩
  rintro ⟨w,input,x,xx,ok⟩
  exact ⟨x,xx,(read _ (Fin.cases xx inside)).mpr ⟨w,input,congrArg χ (eq x w) ▸ ok⟩⟩

theoremₛ Rdf_closed_d.fragment_l {χ : (Fin (m+1) → M.Domain) → Prop}
    (test : L χ) (part : L (n := 2) (fun z => Rg_part_d ω X v (z 0) (z 1))) :
    L (n := m+1) (fun z => ∃ w, M.mem w X ∧ Rg_part_d ω X v (z 0) w ∧
      χ (Fin.cases w (fun i : Fin m => z i.succ))) := by
  have a := rules.rename part (Fin.cases (1 : Fin (m+2)) (fun _ => 0))
  have b := rules.rename test (Fin.cases (0 : Fin (m+2)) (fun i => i.succ.succ))
  refine rules.congr (rules.ex (rules.conj a b)) fun z _ => ?_
  refine exists_congr fun w => and_congr_right fun _ => and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))
  exact funext (Fin.cases rfl fun _ => rfl)

end YesMetaZFC.SetTheory.InnerModel
