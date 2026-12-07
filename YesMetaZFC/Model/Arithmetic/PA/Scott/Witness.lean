import YesMetaZFC.Model.Arithmetic.PA.Scott.Language

/-! # 可数常量语言的有限支撑与见证子模型 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective
set_option autoImplicit false
local_alias "s" => sort_m.num

mutual
private theorem term_bound {Γ Δ : List sort_m} {k : Nat} : ∀ {u : sort_m} (t : Term (lang Nat) Γ Δ u),
    tm_code nat_sym t < k → ∃ q : Term (fin_l k) Γ Δ u, (all_l k).tm q = t
  | _, .bvar i, _ => ⟨.bvar i,rfl⟩
  | _, .fvar i, _ => ⟨.fvar i,rfl⟩
  | _, .app (Sum.inl f) ts, h => by
    obtain ⟨q,rfl⟩ := args_bound ts (Nat.lt_trans (field_lt 2 _ _).2 h)
    exact ⟨.app (Sum.inl f) q,rfl⟩
  | _, .app (Sum.inr i) .nil, h => by
    have hi := Nat.lt_trans (field_lt 2 (i+4) 0).1 h
    exact ⟨const_tm ⟨i,by omega⟩,rfl⟩
private theorem args_bound {Γ Δ : List sort_m} {k : Nat} : ∀ {l : List sort_m} (ts : Arguments (lang Nat) Γ Δ l),
    args_code nat_sym ts < k → ∃ q : Arguments (fin_l k) Γ Δ l, (all_l k).args q = ts
  | _, .nil, _ => ⟨.nil,rfl⟩
  | _, .cons t ts, h => by
    obtain ⟨x,rfl⟩ := term_bound t (Nat.lt_trans (left_lt _ _ : tm_code nat_sym t < _) h)
    obtain ⟨xs,rfl⟩ := args_bound ts (Nat.lt_trans (right_lt _ _ : args_code nat_sym ts < _) h)
    exact ⟨.cons x xs,rfl⟩
end

theorem formula_bound {Γ Δ : SortContext (lang Nat)} (p : Formula (lang Nat) Γ Δ) {k : Nat}
    (h : fm_code nat_sym p < k) : ∃ q : Formula (fin_l k) Γ Δ, (all_l k).fm q = p := by
  induction p with
  | falsum => exact ⟨.falsum,rfl⟩
  | truth => exact ⟨.truth,rfl⟩
  | rel r _ => exact nomatch r
  | equal t u =>
    obtain ⟨t,rfl⟩ := term_bound t (Nat.lt_trans (field_lt 2 _ _).1 h)
    obtain ⟨u,rfl⟩ := term_bound u (Nat.lt_trans (field_lt 2 _ _).2 h)
    exact ⟨.equal t u,rfl⟩
  | neg p ih | forallE _ p ih | existsE _ p ih =>
    obtain ⟨q,rfl⟩ := ih (Nat.lt_trans (right_lt _ _) h)
    first | exact ⟨.neg q,rfl⟩ | exact ⟨.forallE _ q,rfl⟩ | exact ⟨.existsE _ q,rfl⟩
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    obtain ⟨p,rfl⟩ := ip (Nat.lt_trans (field_lt _ _ _).1 h)
    obtain ⟨q,rfl⟩ := iq (Nat.lt_trans (field_lt _ _ _).2 h)
    first | exact ⟨.conj p q,rfl⟩ | exact ⟨.disj p q,rfl⟩ | exact ⟨.imp p q,rfl⟩ | exact ⟨.iff p q,rfl⟩

variable {M : Structure.{0,0,0,0} (lang Nat)}

noncomputable def named_d (M : Structure.{0,0,0,0} (lang Nat)) : ∀ t, M.Carrier t → Prop
  | .num, a => ∃ i, const_val M i = a

noncomputable abbrev witnesses_d (M : Structure.{0,0,0,0} (lang Nat)) :=
  ∀ (p : Formula (lang Nat) [s] []), (Formula.existsE s p).TrueIn M →
    ∃ i, p.satisfies ((Env.empty (M := M)).pushBound (const_val M i))

private theorem named_args {l : List sort_m} (xs : Values (fun t => {a // named_d M t a}) l) :
    ∃ ts : Arguments (lang Nat) [] [] l, ts.eval (Env.empty (M := M)) = xs.map (fun _ a => a.val) := by
  induction xs with
  | nil => exact ⟨.nil,rfl⟩
  | @cons t l a xs h =>
    cases t
    obtain_dep ⟨i,e⟩ := a.property
    obtain_dep ⟨ts,g⟩ := h
    exact ⟨.cons (const_tm i) ts,by simp only [Arguments.eval,Values.map_cons,const_eval_m,e,g]⟩

noncomputable def names_l (h : witnesses_d M) : Substructure_m M where
  carrier := named_d M
  nonempty t := by cases t; exact ⟨const_val M 0,0,rfl⟩
  closed r xs := by
    obtain_dep ⟨ts,e⟩ := named_args xs
    let t : Term (lang Nat) [] [] s := .app r ts
    let p : Formula (lang Nat) [s] [] := .equal (.bvar .here) (t.weakenBound s)
    have test (x : M.Carrier s) : p.satisfies (Env.empty.pushBound x) ↔ x = t.eval Env.empty := by
      change x = (t.weakenBound s).eval (Env.empty.pushBound x) ↔ _
      rw [Term.eval_weakenBound]
    have hp : (Formula.existsE s p).TrueIn M := ⟨_,(test _).mpr rfl⟩
    obtain_dep ⟨i,hi⟩ := h p hp
    refine ⟨i,?_⟩
    change const_val M i = M.funcInterp r _
    rw [← e]
    exact (test _).mp hi

theorem names_surjective_m (h : witnesses_d M) : Function.Surjective (const_val (names_l h).structure_m) := by
  rintro ⟨a, ha⟩
  obtain_dep ⟨i, e⟩ := ha
  exact ⟨i, Subtype.ext e⟩

theorem names_elem_m (h : witnesses_d M) : (names_l h).Elementary_m := by
  apply (names_l h).tarski_vaught_m.mpr
  intro b f t φ ρ hρ hw
  classical
  cases t
  let c {t : sort_m} (x : M.Carrier t) (h : named_d M t x) : Term (lang Nat) [] [] t :=
    match t with | .num => const_tm (Classical.choose h)
  have value (t : sort_m) (x : M.Carrier t) (h : named_d M t x) : (c x h).eval Env.empty = x := by
    cases t; exact Classical.choose_spec h
  let τ : Substitution (lang Nat) b f [] [] := .map (fun i => c _ (hρ.1 i)) (fun i => c _ (hρ.2 i))
  have env : (Env.empty (M := M)).pullback τ = ρ := by
    apply Env.ext
    · intro t i; exact value t (ρ.boundVal i) (hρ.1 i)
    · intro t i; exact value t (ρ.freeVal i) (hρ.2 i)
  let p := φ.substitute (τ.liftBound s)
  have e (x : M.Carrier s) : p.satisfies (Env.empty.pushBound x) ↔ φ.satisfies (ρ.pushBound x) := by
    simp only [p,Formula.satisfies_substitute,Env.pullback_liftBound,env]
  obtain_dep ⟨i,hi⟩ := h p (hw.imp fun x hx => (e x).mpr hx)
  exact ⟨const_val M i,⟨i,rfl⟩,(e _).mp hi⟩

end YesMetaZFC.Model.Arithmetic.PA.Scott
