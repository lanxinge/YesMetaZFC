import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation

/-! # 名字解释下可定义的关系

量词在名字域内取值。关系按已命名的实参计算，可以混用原结构中
翻译来的公式和名字上给出的额外原子判据。显式代入允许实参重复。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {k m n : Nat}
    {D : UnarySchema k} {G : BinarySchema k} {σ : Env M k} {R : M.Domain → N.Domain → Prop}

def Iq_def_d (σ : Env M k) (R : M.Domain → N.Domain → Prop) (P : (Fin n → N.Domain) → Prop) : Prop :=
  ∀ ⦃d⦄ (a : Fin k → Term d) (w : Fin n → Term d),
    (∀ i, (a i).freeSupport = []) → (∀ i, (w i).freeSupport = []) →
    ∃ q : Formula 1 d, q.FreeClosed ∧ ∀ (ρ : Env M d) (y : Fin n → N.Domain),
      (∀ i, (a i).eval ρ = σ.bound i) → (∀ i, R ((w i).eval ρ) (y i)) →
      (Formula.satisfies ρ q ↔ P y)

variable {P Q : (Fin n → N.Domain) → Prop}

theoremₛ Iq_read_d.define_l (h : Iq_read_d D G σ R) (p : Formula 1 n) (cp : p.FreeClosed)
    (law : ∀ η : Env N n, Formula.satisfies η p ↔ P η.bound) : Iq_def_d σ R P := by
  intro d a w ca cw
  obtain_dep ⟨q,cq,read⟩ := iq_translate_l.{u,v} D G p cp a w ca cw
  obtain ⟨z⟩ := N.nonempty
  exact ⟨q,cq,fun ρ y ha hy => (read h ρ ⟨y,fun _ => z⟩ ha hy).trans (law _)⟩

theoremₛ iq_binary_l (p : BinarySchema k) {H : N.Domain → N.Domain → Prop}
    (law : ∀ x y u v, R x u → R y v → (p.denote σ x y ↔ H u v)) :
    Iq_def_d σ R (fun t : Fin 2 → N.Domain => H (t 0) (t 1)) := by
  intro d a w ca cw
  refine ⟨binary_pred_m p a (w 0) (w 1),binary_pred_closed_l _ _ _ _ ca (cw 0) (cw 1),?_⟩
  intro ρ y ha hy
  apply (binary_pred_sat_l p ρ a (w 0) (w 1)).trans
  rw [funext ha]
  exact law _ _ _ _ (hy 0) (hy 1)

namespace Iq_def_d
theoremₛ congr_l (h : Iq_def_d σ R P) (eq : ∀ t, P t ↔ Q t) : Iq_def_d σ R Q :=
  (funext fun t => propext (eq t) : P = Q) ▸ h

theoremₛ subst_l (h : Iq_def_d σ R P) (f : Fin n → Fin m) :
    Iq_def_d σ R (fun t => P (fun i => t (f i))) := by
  intro d a w ca cw
  obtain_dep ⟨q,cq,read⟩ := h a (fun i => w (f i)) ca (fun i => cw (f i))
  exact ⟨q,cq,fun ρ y ha hy => read ρ (fun i => y (f i)) ha fun i => hy (f i)⟩

theoremₛ and_l (h : Iq_def_d σ R P) (g : Iq_def_d σ R Q) :
    Iq_def_d σ R (fun y => P y ∧ Q y) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h a w ca cw
  obtain_dep ⟨q,cq,rq⟩ := g a w ca cw
  exact ⟨.conj p q,⟨cp,cq⟩,fun ρ y ha hy => and_congr (rp ρ y ha hy) (rq ρ y ha hy)⟩

theoremₛ iff_l (h : Iq_def_d σ R P) (g : Iq_def_d σ R Q) :
    Iq_def_d σ R (fun y => P y ↔ Q y) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h a w ca cw
  obtain_dep ⟨q,cq,rq⟩ := g a w ca cw
  exact ⟨.iff p q,⟨cp,cq⟩,fun ρ y ha hy => iff_congr (rp ρ y ha hy) (rq ρ y ha hy)⟩

variable {B : (Fin (n+1) → N.Domain) → Prop}

theoremₛ some_l (h : Iq_def_d σ R B) (read : Iq_read_d D G σ R) :
    Iq_def_d σ R (fun y : Fin n → N.Domain => ∃ z, B (Fin.cases z y)) := by
  intro d a w ca cw
  let e := fun i => (a i).weaken
  have ce i : (e i).freeSupport = [] := by simpa [e] using ca i
  obtain_dep ⟨p,cp,law⟩ := h e (Fin.cases .newest fun i => (w i).weaken)
    ce (Fin.cases rfl (fun i => by simpa using cw i))
  refine ⟨.existsE (.conj (pred_m D e .newest) p),⟨pred_m_freeClosed _ _ _ ce rfl,cp⟩,?_⟩
  intro ρ y ha hy
  have par x i : (e i).eval (ρ.push x) = σ.bound i :=
    (Definitional.Term.eval_weaken ρ x (a i)).trans (ha i)
  have guard x : Formula.satisfies (ρ.push x) (pred_m D e .newest) ↔ ∃ z, R x z := by
    apply (pred_sat_l M D (ρ.push x) e .newest).trans
    rw [funext (par x)]
    exact read.domain x
  have step {x z} (hx : R x z) := law (ρ.push x) (Fin.cases z y) (par x)
    (Fin.cases hx (fun i => by simpa using hy i))
  simp only [Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,guard]
  exact ⟨fun ⟨_,⟨z,hx⟩,ok⟩ => ⟨z,(step hx).mp ok⟩,fun ⟨z,hz⟩ =>
    (read.onto z).imp fun _ hx => ⟨⟨z,hx⟩,(step hx).mpr hz⟩⟩

theoremₛ neg_l (h : Iq_def_d σ R P) : Iq_def_d σ R (fun y => ¬ P y) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h a w ca cw
  exact ⟨.neg p,cp,fun ρ y ha hy => not_congr (rp ρ y ha hy)⟩

theoremₛ all_l (h : Iq_def_d σ R B) (read : Iq_read_d D G σ R) :
    Iq_def_d σ R (fun y : Fin n → N.Domain => ∀ z, B (Fin.cases z y)) := by
  apply (h.neg_l.some_l read).neg_l.congr_l
  intro t
  exact ⟨fun no z => Classical.byContradiction fun bad => no ⟨z,bad⟩,fun all ⟨z,bad⟩ => bad (all z)⟩

/-- 用一个名字固定一个实参，得到少一个变元的关系。 -/
theoremₛ fix_l (h : Iq_def_d σ R B) {x z} (xz : R x z) :
    Iq_def_d (σ.push x) R (fun y : Fin n → N.Domain => B (Fin.cases z y)) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h (fun i => a i.succ) (Fin.cases (a 0) w) (fun i => ca i.succ) (Fin.cases (ca 0) cw)
  exact ⟨p,cp,fun ρ y ha hy => rp ρ (Fin.cases z y) (fun i => ha i.succ)
    (Fin.cases (show R ((a 0).eval ρ) z from (ha 0).symm ▸ xz) (fun i => by simpa using hy i))⟩

/-- 已命名的常数可以直接从参数表取，不必重复增加参数。 -/
theoremₛ at_l (h : Iq_def_d σ R B) (i : Fin k) {z} (iz : R (σ.bound i) z) :
    Iq_def_d σ R (fun y : Fin n → N.Domain => B (Fin.cases z y)) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h a (Fin.cases (a i) w) ca (Fin.cases (ca i) cw)
  exact ⟨p,cp,fun ρ y ha hy => rp ρ (Fin.cases z y) ha
    (Fin.cases (show R ((a i).eval ρ) z from (ha i).symm ▸ iz) (fun i => by simpa using hy i))⟩

end Iq_def_d
/-- 增加一个解释外的参数，已有域和边公式只须跳过这一个位置。 -/
theoremₛ Iq_read_d.extra_l (h : Iq_read_d D G σ R) (x : M.Domain) :
    ∃ D' G', Iq_read_d D' G' (σ.push x) R := by
  let a : Fin k → Term (k+2) := fun i => .bound i.succ.succ
  let b : Fin k → Term (k+3) := fun i => .bound i.succ.succ.succ
  let D' : UnarySchema (k+1) := {
    code := closedₛ[pred_m_freeClosed D a .newest (fun _ => rfl) rfl] pred_m D a .newest }
  let G' : BinarySchema (k+1) := {
    code := closedₛ[binary_pred_closed_l G b (.bound 1) .newest (fun _ => rfl) rfl rfl]
      binary_pred_m G b (.bound 1) .newest }
  refine ⟨D',G',fun u => ?_,h.onto,?_⟩
  · apply Iff.trans _ (h.domain u)
    simp only [D',schema_read,pred_sat_l]
    rfl
  · intro p t y z py tz
    apply Iff.trans _ (h.edge py tz)
    simp only [G',schema_read,binary_pred_sat_l]
    rfl

end YesMetaZFC.SetTheory.Internal
