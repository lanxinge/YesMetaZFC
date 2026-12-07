import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 任意原公式在固定关系图上的有界解释 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 原公式的量词限制在载体上，成员原子只查询给定关系图。 -/
noncomputable def rr_rel0_m : {n d : Nat} → Formula 1 n → Term d → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .truth, _, _, _ => .truth
  | _, _, .mem s t, _, R, v => rd_entry0_m (s.bind v) (t.bind v) R
  | _, _, .atom .extensionalEq _ ts, D, R, v => Formula.forallMem D
      (.iff (rd_entry0_m .newest ((ts 0).bind v).weaken R.weaken)
        (rd_entry0_m .newest ((ts 1).bind v).weaken R.weaken))
  | _, _, .atom .subset _ ts, D, R, v => Formula.forallMem D
      (.imp (rd_entry0_m .newest ((ts 0).bind v).weaken R.weaken)
        (rd_entry0_m .newest ((ts 1).bind v).weaken R.weaken))
  | _, _, .neg φ, D, R, v => .neg (rr_rel0_m φ D R v)
  | _, _, .conj φ ψ, D, R, v => .conj (rr_rel0_m φ D R v) (rr_rel0_m ψ D R v)
  | _, _, .disj φ ψ, D, R, v => .disj (rr_rel0_m φ D R v) (rr_rel0_m ψ D R v)
  | _, _, .imp φ ψ, D, R, v => .imp (rr_rel0_m φ D R v) (rr_rel0_m ψ D R v)
  | _, _, .iff φ ψ, D, R, v => .iff (rr_rel0_m φ D R v) (rr_rel0_m ψ D R v)
  | _, _, .existsE φ, D, R, v => Formula.existsMem D
      (rr_rel0_m φ D.weaken R.weaken (Fin.cases .newest (fun i => (v i).weaken)))
  | _, _, .forallE φ, D, R, v => Formula.forallMem D
      (rr_rel0_m φ D.weaken R.weaken (Fin.cases .newest (fun i => (v i).weaken)))

theorem rr_rel0_delta_l {n d} (φ : Formula 1 n) (D R : Term d) (v : Fin n → Term d) :
    (rr_rel0_m φ D R v).IsDelta0 := by
  induction φ generalizing d with
  | falsum => exact .falsum
  | truth => exact .truth
  | mem => exact rd_entry0_delta_l ..
  | atom a =>
    cases a
    · exact .forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
    · exact .forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  | neg _ ih => exact .neg (ih ..)
  | conj _ _ ih jh => exact .conj (ih ..) (jh ..)
  | disj _ _ ih jh => exact .disj (ih ..) (jh ..)
  | imp _ _ ih jh => exact .imp (ih ..) (jh ..)
  | iff _ _ ih jh => exact .iff (ih ..) (jh ..)
  | existsE _ ih => exact .existsMem _ (ih ..)
  | forallE _ ih => exact .forallMem _ (ih ..)

theorem rr_rel0_closed_l {n d} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (D R : Term d) (v : Fin n → Term d) (d0 : D.freeSupport = []) (r0 : R.freeSupport = [])
    (v0 : ∀ i, (v i).freeSupport = []) : (rr_rel0_m φ D R v).FreeClosed := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hc
  case falsum | truth => trivial
  case mem s t =>
    exact rd_entry0_m_freeClosed _ _ _
      ((Definitional.Term.freeSupport_bind_of_closed v v0 s).trans hc.1)
      ((Definitional.Term.freeSupport_bind_of_closed v v0 t).trans hc.2) r0
  case atom r hr ts =>
    have h0 := (Definitional.Term.freeSupport_bind_of_closed v v0 (ts 0)).trans (hc 0)
    have h1 := (Definitional.Term.freeSupport_bind_of_closed v v0 (ts 1)).trans (hc 1)
    cases r <;> simp -implicitDefEqProofs [rr_rel0_m,Formula.forallMem,Definitional.Formula.FreeClosed,d0,r0,h0,h1]
  case neg φ ih => exact ih hc D R v d0 r0 v0
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    exact ⟨ih hc.1 D R v d0 r0 v0,jh hc.2 D R v d0 r0 v0⟩
  case existsE φ ih | forallE φ ih =>
    exact ⟨⟨rfl,by simpa using d0⟩,ih hc D.weaken R.weaken _ (by simpa using d0)
      (by simpa using r0) (Fin.cases rfl (fun i => by simpa using v0 i))⟩

theorem rr_rel0_sat_l (ext : Extensional M) (I : kpair_convention_l.Interpretation M)
    {n d} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (ρ : Env M d) (D R : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (rr_rel0_m φ D R v) ↔
      Rr_denote_d I (D.eval ρ) (R.eval ρ) φ (fun i => (v i).eval ρ) := by
  have entry (x y R : M.Domain) : M.PairMember I x y R ↔ Rd_entry_d x y R := by
    have codes (p : M.Domain) : I.Codes p x y ↔ KPair_d M p x y := by
      let ρ : Env M 3 := ⟨fun i => [p,x,y].get i,fun _ => p⟩
      exact (I.satisfies_code_iff ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        (kpair_sat_l M ext ρ (.bound 0) (.bound 1) (.bound 2))
    exact exists_congr fun p => and_congr (codes p) Iff.rfl
  have term {n d} (ρ : Env M d) (D : Term d) (v : Fin n → Term d) (t : Term n)
      (ht : t.freeSupport = []) : (t.bind v).eval ρ = t.eval ⟨fun i => (v i).eval ρ,fun _ => D.eval ρ⟩ := by
    cases t with
    | free _ => simp at ht
    | bound _ => rfl
  induction φ generalizing d with
  | falsum | truth => simp only [rr_rel0_m,Rr_denote_d,Formula.satisfies_falsum_iff,Formula.satisfies_truth_iff]
  | mem s t => simp only [rr_rel0_m,Rr_denote_d,rd_entry0_sat_l ext,term ρ D v s hc.1,term ρ D v t hc.2,entry]
  | atom a hr ts =>
    cases a <;> simp only [rr_rel0_m,Rr_denote_d,Formula.satisfies_forallMem_iff,rd_entry0_sat_l ext,
      Formula.satisfies_iff_iff,Formula.satisfies_imp_iff,Definitional.Term.eval_weaken,Definitional.Term.eval_newest,
      term ρ D v (ts 0) (hc 0),term ρ D v (ts 1) (hc 1),entry]
  | neg _ ih => exact not_congr (ih hc ρ D R v)
  | conj _ _ ih jh => exact and_congr (ih hc.1 ρ D R v) (jh hc.2 ρ D R v)
  | disj _ _ ih jh => exact or_congr (ih hc.1 ρ D R v) (jh hc.2 ρ D R v)
  | imp _ _ ih jh => exact imp_congr (ih hc.1 ρ D R v) (jh hc.2 ρ D R v)
  | iff _ _ ih jh => exact iff_congr (ih hc.1 ρ D R v) (jh hc.2 ρ D R v)
  | existsE ψ ih | forallE ψ ih =>
    let f : Fin (_+1) → Term (d+1) := Fin.cases .newest (fun i => (v i).weaken)
    have row x : (fun i => (f i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun i => by simp only [f,Fin.cases_succ,Definitional.Term.eval_weaken]))
    have body x := ih hc (ρ.push x) D.weaken R.weaken f
    simp only [Definitional.Term.eval_weaken,row] at body
    first
    | exact (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun x => and_congr_right fun _ => body x)
    | exact (Formula.satisfies_forallMem_iff ..).trans (forall_congr' fun x => imp_congr_right fun _ => body x)

end YesMetaZFC.SetTheory.Internal
