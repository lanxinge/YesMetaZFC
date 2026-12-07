import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # Kuratowski 关系码上的有界公式解释 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 量词遍历关系载体，原子从实际关系图的成员中读取配对。 -/
noncomputable def rr0_rel_m : {n d : Nat} → Formula 1 n → Term d → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .truth, _, _, _ => .truth
  | _, _, .mem s t, _, R, e => rd_entry0_m (s.bind e) (t.bind e) R
  | _, _, .atom .extensionalEq _ ts, X, R, e => Formula.forallMem X
      (.iff (rd_entry0_m .newest ((ts 0).bind e).weaken R.weaken)
        (rd_entry0_m .newest ((ts 1).bind e).weaken R.weaken))
  | _, _, .atom .subset _ ts, X, R, e => Formula.forallMem X
      (.imp (rd_entry0_m .newest ((ts 0).bind e).weaken R.weaken)
        (rd_entry0_m .newest ((ts 1).bind e).weaken R.weaken))
  | _, _, .neg φ, X, R, e => .neg (rr0_rel_m φ X R e)
  | _, _, .conj φ ψ, X, R, e => .conj (rr0_rel_m φ X R e) (rr0_rel_m ψ X R e)
  | _, _, .disj φ ψ, X, R, e => .disj (rr0_rel_m φ X R e) (rr0_rel_m ψ X R e)
  | _, _, .imp φ ψ, X, R, e => .imp (rr0_rel_m φ X R e) (rr0_rel_m ψ X R e)
  | _, _, .iff φ ψ, X, R, e => .iff (rr0_rel_m φ X R e) (rr0_rel_m ψ X R e)
  | _, _, .existsE φ, X, R, e => Formula.existsMem X
      (rr0_rel_m φ X.weaken R.weaken (Fin.cases .newest (fun i => (e i).weaken)))
  | _, _, .forallE φ, X, R, e => Formula.forallMem X
      (rr0_rel_m φ X.weaken R.weaken (Fin.cases .newest (fun i => (e i).weaken)))

theorem rr0_rel_delta_l {n d} (φ : Formula 1 n) (X R : Term d) (e : Fin n → Term d) :
    (rr0_rel_m φ X R e).IsDelta0 := by
  induction φ generalizing d with
  | falsum => exact .falsum
  | truth => exact .truth
  | mem => exact rd_entry0_delta_l ..
  | atom r =>
    cases r
    · exact .forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
    · exact .forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  | neg _ ih => exact .neg (ih ..)
  | conj _ _ ih jh => exact .conj (ih ..) (jh ..)
  | disj _ _ ih jh => exact .disj (ih ..) (jh ..)
  | imp _ _ ih jh => exact .imp (ih ..) (jh ..)
  | iff _ _ ih jh => exact .iff (ih ..) (jh ..)
  | existsE _ ih => exact .existsMem _ (ih ..)
  | forallE _ ih => exact .forallMem _ (ih ..)

@[simp] theorem rr0_rel_closed_l {n d} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (X R : Term d) (e : Fin n → Term d) (hX : X.freeSupport = []) (hR : R.freeSupport = [])
    (he : ∀ i, (e i).freeSupport = []) : (rr0_rel_m φ X R e).FreeClosed := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum | truth => trivial
  case mem s t =>
    exact rd_entry0_m_freeClosed _ _ _
      ((Definitional.Term.freeSupport_bind_of_closed e he s).trans hφ.1)
      ((Definitional.Term.freeSupport_bind_of_closed e he t).trans hφ.2) hR
  case atom r hr ts =>
    have h0 := (Definitional.Term.freeSupport_bind_of_closed e he (ts 0)).trans (hφ 0)
    have h1 := (Definitional.Term.freeSupport_bind_of_closed e he (ts 1)).trans (hφ 1)
    cases r <;> simp -implicitDefEqProofs [rr0_rel_m, Formula.forallMem, Definitional.Formula.FreeClosed, hX, hR, h0, h1]
  case neg φ ih => exact ih hφ X R e hX hR he
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    exact ⟨ih hφ.1 X R e hX hR he, jh hφ.2 X R e hX hR he⟩
  case existsE φ ih | forallE φ ih =>
    exact ⟨⟨rfl, by simpa using hX⟩, ih hφ X.weaken R.weaken _ (by simpa using hX)
      (by simpa using hR) (Fin.cases rfl (fun i => by simpa using he i))⟩

variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

include kp in
/-- 有界编译与原关系解释逐公式相同。 -/
theorem rr0_rel_sat_l {n d} (φ : Formula 1 n) (ρ : Env M d) (X R : Term d) (e : Fin n → Term d) :
    Formula.satisfies ρ (rr0_rel_m φ X R e) ↔ Formula.satisfies ρ (rr_rel_m kpair_convention_l φ X R e) := by
  induction φ generalizing d with
  | falsum | truth => rfl
  | mem =>
    simp only [rr0_rel_m,rr_rel_m,rd_entry0_sat_l kp.1,Formula.satisfies_orderedPairMem_iff I] <;> rfl
  | atom r =>
    cases r <;> (simp only [rr0_rel_m,rr_rel_m,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_imp_iff,rd_entry0_sat_l kp.1,Formula.satisfies_orderedPairMem_iff I]; rfl)
  | neg _ ih => exact not_congr (ih ..)
  | conj _ _ ih jh => exact and_congr (ih ..) (jh ..)
  | disj _ _ ih jh => exact or_congr (ih ..) (jh ..)
  | imp _ _ ih jh => exact imp_congr (ih ..) (jh ..)
  | iff _ _ ih jh => exact iff_congr (ih ..) (jh ..)
  | existsE _ ih =>
    simp only [rr0_rel_m,rr_rel_m,Formula.satisfies_existsMem_iff]
    exact exists_congr fun x => and_congr_right fun _ => ih (ρ.push x) ..
  | forallE _ ih =>
    simp only [rr0_rel_m,rr_rel_m,Formula.satisfies_forallMem_iff]
    exact forall_congr' fun x => imp_congr_right fun _ => ih (ρ.push x) ..

theorem rr0_rel_anchor_sat_l {n d} (φ : {body : Formula 1 n // body.FreeClosed}) (ρ : Env M d)
    (X R : Term d) (e : Fin n → Term d) :
    Formula.satisfies ρ (rr0_rel_m φ.val X R e) ↔
      Rr_denote_d I (X.eval ρ) (R.eval ρ) φ.val (fun i => (e i).eval ρ) :=
  (rr0_rel_sat_l kp φ.val ρ X R e).trans (rr_rel_anchor_sat_l I φ ρ X R e)

set_predicate Rf_fun0_d / rf_fun0_m (X R D f) in M using kp :=
  ⟪D ∈ X ∧ f ∈ X ∧ (∃ B ∈ X,
    rr0_rel_anchor_sat_l[⟨fn0_m .newest (.bound 1) (.bound 2), fn0_m_freeClosed _ _ _ rfl rfl rfl⟩]
      (X,R,rowₛ[D,B,f]))⟫

set_predicate Rf_val0_d / rf_val0_m (X R p x f) in M using kp :=
  ⟪p ∈ X ∧ x ∈ X ∧ f ∈ X ∧
    rr0_rel_anchor_sat_l[⟨rd_entry0_m .newest (.bound 1) (.bound 2), rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩]
      (X,R,rowₛ[p,x,f])⟫

theorem rf_fun0_delta_l {n} (X R D f : Term n) : (rf_fun0_m X R D f).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.existsMem _ (rr0_rel_delta_l ..)))

theorem rf_val0_delta_l {n} (X R p x f : Term n) : (rf_val0_m X R p x f).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.conj (.mem _ _) (rr0_rel_delta_l ..)))

theorem rf_fun0_iff_l {X R D f : M.Domain} : Rf_fun0_d kp X R D f ↔ Rf_fun_d I X R D f := by
  let ρ : Env M 4 := ⟨fun i => [X,R,D,f].get i,fun _ => X⟩
  exact (rf_fun_read_l I ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    (rf_fun_sat_l I ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))

theorem rf_val0_iff_l {X R p x f : M.Domain} : Rf_val0_d kp X R p x f ↔ Rf_val_d I X R p x f := by
  let ρ : Env M 5 := ⟨fun i => [X,R,p,x,f].get i,fun _ => X⟩
  exact (rf_val_read_l I ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    (rf_val_sat_l I ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))

end YesMetaZFC.SetTheory.Internal
