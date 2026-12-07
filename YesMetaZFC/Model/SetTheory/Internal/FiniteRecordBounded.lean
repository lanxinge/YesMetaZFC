import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

/-! # 同一有界集合中的有限记录 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def rt_lift_m {d} (n : Nat) (t : Term d) : Term (d+n) :=
  t.rename (fun i => ⟨n+i.val,by omega⟩)

@[simp] theorem rt_lift_eval_l {d n} (ρ : Env M d) (v : Fin n → M.Domain) (t : Term d) :
    (rt_lift_m n t).eval (rt_push_d ρ n v) = t.eval ρ := by
  cases t with
  | bound i => exact rt_push_old_l ρ v i
  | free i => exact congrFun (rt_push_free_l ρ v) i

/-- 和原有限元组量词采用同一个坐标次序，各坐标都限制在外围给定的集合。 -/
noncomputable def rt_bexists_m {d} : (n : Nat) → Term d → Formula 1 (d+n) → Formula 1 d
  | 0, _, φ => φ
  | n+1, U, φ => rt_bexists_m n U (Formula.existsMem (rt_lift_m n U) φ)

theorem rt_bexists_delta_l {d n} (U : Term d) {φ : Formula 1 (d+n)}
    (hφ : φ.IsDelta0) : (rt_bexists_m n U φ).IsDelta0 := by
  induction n with
  | zero => exact hφ
  | succ n ih => exact ih (.existsMem _ hφ)

@[simp] theorem rt_bexists_closed_l {d n} (U : Term d) (φ : Formula 1 (d+n))
    (hU : U.freeSupport = []) (hφ : φ.FreeClosed) : (rt_bexists_m n U φ).FreeClosed := by
  induction n with
  | zero => exact hφ
  | succ n ih => exact ih _ ⟨⟨rfl,by simpa [rt_lift_m] using hU⟩,hφ⟩

theorem rt_bexists_sat_l {d n} (ρ : Env M d) (U : Term d) (φ : Formula 1 (d+n)) :
    Formula.satisfies ρ (rt_bexists_m n U φ) ↔ ∃ v : Fin n → M.Domain,
      (∀ i, M.mem (v i) (U.eval ρ)) ∧ Formula.satisfies (rt_push_d ρ n v) φ := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0,fun i => Fin.elim0 i,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ n ih =>
    rw [rt_bexists_m, ih]
    simp only [Formula.satisfies_existsMem_iff,rt_lift_eval_l]
    constructor
    · rintro ⟨v,b,x,hx,h⟩
      refine ⟨(Fin.cases x v : Fin (n+1) → M.Domain),Fin.cases hx b,?_⟩
      simpa only [rt_push_d,Fin.cases_zero,Fin.cases_succ] using h
    · rintro ⟨v,b,h⟩
      exact ⟨fun i => v i.succ,fun i => b i.succ,v 0,b 0,h⟩

/-- 右嵌套的尾坐标总在当前配对的两层成员界内。 -/
noncomputable def rt_tuple0_m {d} : {n : Nat} → (Fin (n+1) → Term d) → Term d → Formula 1 d
  | 0, v, p => Formula.extensionalEq p (v 0)
  | n+1, v, p => Formula.existsMem p (Formula.existsMem .newest
      (.conj (kpair0_m p.weaken.weaken (v 0).weaken.weaken .newest)
        (rt_tuple0_m (n := n) (fun i => (v i.succ).weaken.weaken) .newest)))

theorem rt_tuple0_delta_l {d n} (v : Fin (n+1) → Term d) (p : Term d) :
    (rt_tuple0_m v p).IsDelta0 := by
  induction n generalizing d with
  | zero => exact .atom _ _ _
  | succ n ih => exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ih ..)))

@[simp] theorem rt_tuple0_closed_l {d n} (v : Fin (n+1) → Term d) (p : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hp : p.freeSupport = []) : (rt_tuple0_m v p).FreeClosed := by
  induction n generalizing d with
  | zero => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨hp,hv 0⟩
  | succ n ih =>
    exact ⟨⟨rfl,by simpa using hp⟩,⟨rfl,rfl⟩,
      kpair0_m_freeClosed _ _ _ (by simpa using hp) (by simpa using hv 0) rfl,
      ih _ _ (fun i => by simpa using hv i.succ) rfl⟩

theorem rt_tuple0_sat_l (hE : Extensional M) {d n} (ρ : Env M d) (v : Fin (n+1) → Term d) (p : Term d) :
    Formula.satisfies ρ (rt_tuple0_m v p) ↔ Rt_tuple_d (fun i => (v i).eval ρ) (p.eval ρ) := by
  induction n generalizing d with
  | zero => exact Formula.satisfies_extensionalEq_iff_eq hE ..
  | succ n ih =>
    simp only [rt_tuple0_m,Rt_tuple_d,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l hE,ih,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    refine ⟨fun ⟨w,_,q,_,pair,t⟩ => ⟨q,pair,t⟩,?_⟩
    rintro ⟨q,pair,t⟩
    obtain_dep ⟨w,wp,qw⟩ := (kpair_union_l M pair q).mpr (.inr rfl)
    exact_pack ⟨w,wp,q,qw,pair,t⟩

end YesMetaZFC.SetTheory.Internal
