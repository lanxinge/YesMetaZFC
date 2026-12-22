import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation

/-! # 名字解释在可定义子结构上的限制

用一个已有名字作参数。量词域由旧名字域和截取公式的译文相交得到，
两个保留名字之间的关系仍按原有读法判定。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {L : Structure.{w}}
    {k : Nat} {D : UnarySchema k} {E : BinarySchema k} {σ : Env M k}
    {R : M.Domain → N.Domain → Prop} {a : M.Domain} {b : N.Domain}

theoremₛ Iq_read_d.induced_l (h : Iq_read_d D E σ R)
    (e : L.Domain → N.Domain) (mem : ∀ x y, L.mem x y ↔ N.mem (e x) (e y))
    (ab : R a b) (p : Formula 1 2) (cp : p.FreeClosed)
    (cut : ∀ x, Formula.satisfies (⟨Fin.cases x (fun _ => b),fun _ => b⟩ : Env N 2) p ↔
      ∃ y, e y = x) :
    ∃ D' E', Iq_read_d D' E' (σ.push a) (fun x y => R x (e y)) := by
  obtain_dep ⟨q,cq,read⟩ := h.truth_l p cp
  let u : Fin k → Term (k+2) := fun i => .bound i.succ.succ
  let v : Fin k → Term (k+3) := fun i => .bound i.succ.succ.succ
  let D' : UnarySchema (k+1) := {
    code := closedₛ[And.intro (pred_m_freeClosed D u .newest (fun _ => rfl) rfl) cq]
      .conj (pred_m D u .newest) q }
  let E' : BinarySchema (k+1) := {
    code := closedₛ[binary_pred_closed_l E v (.bound 1) .newest (fun _ => rfl) rfl rfl]
      binary_pred_m E v (.bound 1) .newest }
  refine ⟨D',E',?_,?_,?_⟩
  · intro x
    have test : D'.denote (σ.push a) x ↔ D.denote σ x ∧ Formula.satisfies ((σ.push a).push x) q := by
      simp only [D',schema_read,Formula.satisfies_conj_iff,pred_sat_l]
      rfl
    have val {y} (xy : R x y) : Formula.satisfies ((σ.push a).push x) q ↔ ∃ z, e z = y := by
      let η : Env N 2 := ⟨Fin.cases y (fun _ => b),fun _ => b⟩
      exact (read (Fin.cases x (fun _ => a)) η (Fin.cases xy (fun _ => ab))).trans (cut y)
    apply test.trans
    constructor
    · chaseₛ [h.domain, val]
    · rintro ⟨z,xz⟩
      exact ⟨(h.domain x).mpr ⟨e z,xz⟩,(val xz).mpr ⟨z,rfl⟩⟩
  · exact fun z => h.onto (e z)
  · intro x y z t xz yt
    apply Iff.trans _ ((h.edge xz yt).trans (mem z t).symm)
    exact readₛ binary_pred_sat_l ..

end YesMetaZFC.SetTheory.Internal
