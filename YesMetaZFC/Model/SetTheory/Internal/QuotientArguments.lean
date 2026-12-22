import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation

/-! # 名字解释中的参数与二元关系

有限个参数逐个取名。若名字有一个可定义的实参表示，就把对应名称代入，
保留原结构中给定二元关系的两个实参。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {l k n : Nat}
    {D : UnarySchema k} {G : BinarySchema k} {σ : Env M k} {R : M.Domain → N.Domain → Prop}

namespace Iq_read_d
variable (h : Iq_read_d D G σ R)
include h

theoremₛ params_l (y : Fin n → N.Domain) : ∃ x : Fin n → M.Domain, ∀ i, R (x i) (y i) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨a,ha⟩ := h.onto (y 0)
    obtain_dep ⟨f,hf⟩ := ih fun i => y i.succ
    exact ⟨Fin.cases a f,Fin.cases ha (fun i => hf i)⟩

/-- 原二元公式中已有的参数可以任意取名。 -/
theoremₛ binary_l (φ : BinarySchema n) (η : Env N n) :
    ∃ (ψ : BinarySchema (k+n)) (ρ : Env M (k+n)), ∀ x y a b, R x a → R y b →
      (ψ.denote ρ x y ↔ φ.denote η a b) := by
  obtain_dep ⟨w,par⟩ := h.params_l η.bound
  obtain_dep ⟨q,cq,read⟩ := h.truth_l φ.code.erase φ.code.closed
  refine ⟨⟨closedₛ[cq] q⟩,rt_push_d σ n w,fun x y a b xa yb => ?_⟩
  simp only [schema_read]
  apply Iff.trans _ (BinarySchema.denote_iff φ η a b).symm
  exact read (Fin.cases y (Fin.cases x w)) ((η.push a).push b)
    (Fin.cases yb (Fin.cases xa (fun i => par i)))

end Iq_read_d

/-- 同一张可定义图可以作用在二元关系的两个输入上。 -/
theoremₛ iq_precompose_l (q : BinarySchema k) (ρ : Env M k)
    (p : BinarySchema 2) (b a : M.Domain) :
    ∃ ψ : BinarySchema (k+2), ∀ x y, ψ.denote ((ρ.push a).push b) x y ↔
      ∃ u v, p.denote (⟨Fin.cases b (fun _ => a),fun _ => a⟩ : Env M 2) x u ∧
        p.denote ⟨Fin.cases b (fun _ => a),fun _ => a⟩ y v ∧ q.denote ρ u v := by
  let s : Fin 2 → Term (k+6) := Fin.cases (.bound 4) (fun _ => .bound 5)
  let t : Fin k → Term (k+6) := fun i => .bound i.succ.succ.succ.succ.succ.succ
  have cs i : (s i).freeSupport = [] := Fin.cases rfl (fun _ => rfl) i
  have ct i : (t i).freeSupport = [] := rfl
  let ψ : BinarySchema (k+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,cs,ct]]
      .existsE (.existsE (.conj (binary_pred_m p s (.bound 3) (.bound 1))
        (.conj (binary_pred_m p s (.bound 2) .newest) (binary_pred_m q t (.bound 1) .newest)))) }
  refine ⟨ψ,fun x y => ?_⟩
  simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,binary_pred_sat_l]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  let η := (((((ρ.push a).push b).push x).push y).push u).push v
  have eq : (fun i => (s i).eval η) = Fin.cases b (fun _ => a) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [eq]
  rfl

end YesMetaZFC.SetTheory.Internal
