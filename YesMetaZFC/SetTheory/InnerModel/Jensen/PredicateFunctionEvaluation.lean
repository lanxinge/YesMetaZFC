import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 用有限列函数的逐点值作公式实参

给定 f₀,…,fₙ 和公共值域 T。先在 T 中同时量化这些函数在 s 处的值，
再加入一个候选 y 并代入有界公式。所得二元模式仍为有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

private noncomputable def rv_bind_m {d} (i : Fin d) : (n : Nat) → Formula 1 (d+n) → Formula 1 d
  | 0, φ => φ
  | n+1, φ => rv_bind_m i n (Formula.existsMem (.bound ⟨n+i.val,by omega⟩) φ)

private theoremₛ rv_bind_delta_l {d n} (i : Fin d) {φ : Formula 1 (d+n)} (h : φ.IsDelta0) :
    (rv_bind_m i n φ).IsDelta0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.existsMem _ h)

private theoremₛ rv_bind_closed_l {d n} (i : Fin d) {φ : Formula 1 (d+n)} (h : φ.FreeClosed) :
    (rv_bind_m i n φ).FreeClosed := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [rv_bind_m]
    apply ih
    simp -implicitDefEqProofs [h]

private theoremₛ rv_bind_sat_l {d n} (i : Fin d) (η : Env M d) (φ : Formula 1 (d+n)) :
    Formula.satisfies η (rv_bind_m i n φ) ↔ ∃ v : Fin n → M.Domain,
      (∀ j, M.mem (v j) (η.bound i)) ∧ Formula.satisfies (rt_push_d η n v) φ := by
  induction n with
  | zero => exact ⟨fun h => ⟨Fin.elim0,fun j => j.elim0,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ n ih =>
    rw [rv_bind_m,ih]
    simp only [Formula.satisfies_existsMem_iff,Definitional.Term.eval,rt_push_old_l]
    constructor
    · rintro ⟨v,ok,x,h,g⟩
      refine ⟨(Fin.cases x v : Fin (n+1) → M.Domain),Fin.cases h ok,?_⟩
      simpa only [rt_push_d,Fin.cases_zero,Fin.cases_succ] using g
    · rintro ⟨v,ok,h⟩
      exact ⟨fun j => v j.succ,fun j => ok j.succ,v 0,ok 0,h⟩

private theoremₛ rv_conj_delta_l {d n} {φ : Fin n → Formula 1 d} (h : ∀ i, (φ i).IsDelta0) :
    (rb_conj_m φ).IsDelta0 := by
  induction n with
  | zero => exact .truth
  | succ n ih => exact .conj (h 0) (ih (fun i => h i.succ))

/-- 首个参数是量词界，余下的参数逐一存函数图。 -/
theoremₛ rv_function_eval_l (ext : Extensional M) {n} (φ : Formula 1 (n+1))
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    ∃ ψ : Delta0BinarySchema (n+1), ∀ (η : Env M (n+1)) (y s),
      ψ.denote η y s ↔ ∃ v : Fin n → M.Domain,
        (∀ i, M.mem (v i) (η.bound 0)) ∧ (∀ i, Rd_entry_d s (v i) (η.bound i.succ)) ∧
          Formula.satisfies ((⟨v,η.free⟩ : Env M n).push y) φ := by
  let old (i : Fin (n+1+2)) : Term (n+1+2+n) := .bound ⟨n+i.val,by omega⟩
  let val (i : Fin n) : Term (n+1+2+n) := .bound ⟨i.val,by omega⟩
  let link (i : Fin n) := rd_entry0_m (old 0) (val i) (old i.succ.succ.succ)
  let arg : Fin (n+1) → Term (n+1+2+n) := Fin.cases (old 1) val
  let body : Formula 1 (n+1+2+n) := (rb_conj_m link).conj (φ.bind arg)
  have free : ∀ i, (arg i).freeSupport = [] := Fin.cases rfl (fun i => rfl)
  have cl : body.FreeClosed := ⟨(rb_conj_closed_l _).mpr (fun i =>
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl),
    (Definitional.Formula.freeClosed_bind_iff_of_closed arg free φ).mpr hc⟩
  have dt : body.IsDelta0 := .conj (rv_conj_delta_l fun i => rd_entry0_delta_l ..) (hd.bind_l arg)
  let op := rv_bind_m 2 n body
  have co : op.FreeClosed := rv_bind_closed_l 2 cl
  refine ⟨⟨⟨closedₛ[co] op⟩,?_⟩,?_⟩
  · exact deltaₛ rv_bind_delta_l 2 dt
  intro η y s
  let ρ := (η.push y).push s
  have law (v : Fin n → M.Domain) :
      Formula.satisfies (rt_push_d ρ n v) body ↔
        (∀ i, Rd_entry_d s (v i) (η.bound i.succ)) ∧
          Formula.satisfies ((⟨v,η.free⟩ : Env M n).push y) φ := by
    let ξ := rt_push_d ρ n v
    have new i : (val i).eval ξ = v i := rt_push_new_l ρ v i
    have get i : (old i).eval ξ = ρ.bound i := rt_push_old_l ρ v i
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · refine (rb_conj_sat_l ..).trans (forall_congr' fun i => ?_)
      have rd := rd_entry0_sat_l ext ξ (old 0) (val i) (old i.succ.succ.succ)
      rw [new,get,get] at rd
      exact rd
    · refine (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ ξ (old 0) arg).trans ?_
      exact Formula.closed_env_l _ hc (funext (Fin.cases (get 1) new))
  simp only [schema_read,op,rv_bind_sat_l]
  exact exists_congr fun v => and_congr Iff.rfl (law v)

end YesMetaZFC.SetTheory.InnerModel
