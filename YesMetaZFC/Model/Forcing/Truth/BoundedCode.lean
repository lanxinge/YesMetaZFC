import YesMetaZFC.Model.Forcing.Truth.Truth

/-! # 在闭名称支撑上编译有界的力迫真值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u

noncomputable def fb_param_l {n} (i : Fin n) : Fin (n+6) := ⟨i.val + 6,by omega⟩

noncomputable def fb_quant_l {n} : Fin (n+7) → Fin (n+7) :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 5 (Fin.cases 6
    (Fin.cases 0 (fun i => ⟨i.val + 7,by omega⟩)))))))

noncomputable def fb_neg_m {n} (C : Formula 1 (n+6)) : Formula 1 (n+6) :=
  Formula.forallMem (.bound 3)
    (.imp (.neg (Formula.extensionalEq .newest (.bound 2)))
      (.imp (rd_entry0_m .newest (.bound 1) (.bound 3))
        (.neg (C.rename (BoundEmbedding.unaryUnderOne (parameterCount := n + 5))))))
derive_free_closed fb_neg_m

noncomputable def fb_all_m {n} (C : Formula 1 (n+7)) : Formula 1 (n+6) :=
  Formula.forallMem (.bound 5) (C.rename fb_quant_l)
derive_free_closed fb_all_m

noncomputable def fb_imp_m {n} (C D : Formula 1 (n+6)) : Formula 1 (n+6) :=
  fb_neg_m (.conj C (fb_neg_m D))

@[simp] theorem fb_imp_m_freeClosed {n} (C D : Formula 1 (n+6)) (c : C.FreeClosed) (d : D.FreeClosed) :
    (fb_imp_m C D).FreeClosed := fb_neg_m_freeClosed _ ⟨c,fb_neg_m_freeClosed _ d⟩

noncomputable def fb_atom_mem_m {n} (s t : Term n) : Formula 1 (n+6) :=
  fb_mem_m (.bound 3) (.bound 2) (.bound 1) (.bound 5) (.bound 4) .newest
    (s.rename fb_param_l) (t.rename fb_param_l)
derive_free_closed fb_atom_mem_m

noncomputable def fb_atom_eq_m {n} (s t : Term n) : Formula 1 (n+6) :=
  .conj (.mem .newest (.bound 3)) (fb_rel_m (.bound 4) .newest
    (s.rename fb_param_l) (t.rename fb_param_l))
derive_free_closed fb_atom_eq_m

/-- 量词在名称支撑上运行。比较表固定后，编译器本身只产生 Δ₀ 公式。 -/
noncomputable def fb_code_m : {n : Nat} → Formula 1 n → Formula 1 (n+6)
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => fb_atom_mem_m s t
  | _, .atom .extensionalEq _ ts => fb_atom_eq_m (ts 0) (ts 1)
  | _, .atom .subset _ ts => fb_all_m
    (fb_imp_m (fb_atom_mem_m .newest (ts 0).weaken) (fb_atom_mem_m .newest (ts 1).weaken))
  | _, .neg C => fb_neg_m (fb_code_m C)
  | _, .conj C D => .conj (fb_code_m C) (fb_code_m D)
  | _, .disj C D => fb_neg_m (.conj (fb_neg_m (fb_code_m C)) (fb_neg_m (fb_code_m D)))
  | _, .imp C D => fb_imp_m (fb_code_m C) (fb_code_m D)
  | _, .iff C D => .conj (fb_imp_m (fb_code_m C) (fb_code_m D)) (fb_imp_m (fb_code_m D) (fb_code_m C))
  | _, .forallE C => fb_all_m (fb_code_m C)
  | _, .existsE C => fb_neg_m (fb_all_m (fb_neg_m (fb_code_m C)))
termination_by structural _ C => C

theorem fb_code_closed_l {n} (C : Formula 1 n) (h : C.FreeClosed) : (fb_code_m C).FreeClosed := by
  induction C <;> simp only [fb_code_m,Definitional.Formula.FreeClosed] at *
  case mem s t => exact fb_atom_mem_m_freeClosed s t h.1 h.2
  case atom k _ ts =>
    cases k
    · exact fb_atom_eq_m_freeClosed _ _ (h 0) (h 1)
    · exact fb_all_m_freeClosed _ (fb_imp_m_freeClosed _ _
        (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using h 0))
        (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using h 1)))
  case neg C ih => exact fb_neg_m_freeClosed _ (ih h)
  case conj C D ih jh => exact ⟨ih h.1,jh h.2⟩
  case disj C D ih jh =>
    exact fb_neg_m_freeClosed _ ⟨fb_neg_m_freeClosed _ (ih h.1),fb_neg_m_freeClosed _ (jh h.2)⟩
  case imp C D ih jh => exact fb_imp_m_freeClosed _ _ (ih h.1) (jh h.2)
  case iff C D ih jh => exact ⟨fb_imp_m_freeClosed _ _ (ih h.1) (jh h.2),
    fb_imp_m_freeClosed _ _ (jh h.2) (ih h.1)⟩
  case forallE C ih => exact fb_all_m_freeClosed _ (ih h)
  case existsE C ih => exact fb_neg_m_freeClosed _ (fb_all_m_freeClosed _ (fb_neg_m_freeClosed _ (ih h)))

theorem fb_neg_delta_l {n} {C : Formula 1 (n+6)} (h : C.IsDelta0) : (fb_neg_m C).IsDelta0 :=
  .forallMem _ (.imp (.neg (.atom ..)) (.imp (rd_entry0_delta_l ..) (.neg (h.rename_l _))))

theorem fb_code_delta_l {n} (C : Formula 1 n) : (fb_code_m C).IsDelta0 := by
  have imp {n} {C D : Formula 1 (n+6)} (hC : C.IsDelta0) (hD : D.IsDelta0) : (fb_imp_m C D).IsDelta0 :=
    fb_neg_delta_l (.conj hC (fb_neg_delta_l hD))
  induction C <;> try simp only [fb_code_m]
  case falsum => exact .falsum
  case truth => exact .truth
  case mem => exact fb_mem_delta_l ..
  case atom k _ ts =>
    cases k
    · exact .conj (.mem ..) (fb_rel_delta_l ..)
    · exact .forallMem _ ((imp (fb_mem_delta_l ..) (fb_mem_delta_l ..) :
        (fb_imp_m (fb_atom_mem_m .newest (ts 0).weaken) (fb_atom_mem_m .newest (ts 1).weaken)).IsDelta0).rename_l _)
  case neg _ ih => exact fb_neg_delta_l ih
  case conj _ _ ih jh => exact .conj ih jh
  case disj _ _ ih jh => exact fb_neg_delta_l (.conj (fb_neg_delta_l ih) (fb_neg_delta_l jh))
  case imp _ _ ih jh => exact imp ih jh
  case iff _ _ ih jh => exact .conj (imp ih jh) (imp jh ih)
  case forallE _ ih => exact .forallMem _ (ih.rename_l _)
  case existsE _ ih => exact fb_neg_delta_l (.forallMem _ ((fb_neg_delta_l ih).rename_l _))

variable {M : Structure.{u}}

noncomputable def fb_env_l {n} (ρ : Env M n) (B R z S F p : M.Domain) : Env M (n+6) :=
  fenv_l ((ρ.push S).push F) B R z p

variable (M) in
noncomputable def Fb_code_d {n} (B R z S F : M.Domain) (C : Formula 1 (n+6)) (ρ : Env M n) (p : M.Domain) : Prop :=
  Formula.satisfies (fb_env_l ρ B R z S F p) C

theorem fb_env_term_l {n} (ρ : Env M n) (B R z S F p : M.Domain) :
    (fb_env_l ρ B R z S F p).reindex fb_param_l = ρ := by cases ρ; rfl

theorem fb_env_quant_l {n} (ρ : Env M n) (B R z S F p t : M.Domain) :
    ((fb_env_l ρ B R z S F p).push t).reindex fb_quant_l = fb_env_l (ρ.push t) B R z S F p := by
  rw [Env.mk.injEq]
  refine ⟨funext ?_,rfl⟩
  exact Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <|
    Fin.cases rfl <| Fin.cases rfl (fun _ => rfl)

theorem fb_code_neg_l (e : Extensional M) {B R z S F p : M.Domain} {n} (C : Formula 1 (n+6)) (ρ : Env M n) :
    Fb_code_d M B R z S F (fb_neg_m C) ρ p ↔ Neg_d M B R z (Fb_code_d M B R z S F C ρ) p := by
  simp only [Fb_code_d,fb_neg_m,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq e,rd_entry0_sat_l e,
    Formula.satisfies_rename,fb_env_l,fenv_l,Env.reindex_push_unaryUnderOne,Definitional.Term.eval_newest,
    Term.eval_bound_one_push,Term.eval_bound_two_push,Term.eval_bound_three_push]
  exact forall_congr' fun q => ⟨fun h b => h b.1 b.2.1 b.2.2,fun h b nz qp => h ⟨b,nz,qp⟩⟩

theorem fb_code_all_l {B R z S F p : M.Domain} {n} (C : Formula 1 (n+7)) (ρ : Env M n) :
    Fb_code_d M B R z S F (fb_all_m C) ρ p ↔ ∀ t, M.mem t S → Fb_code_d M B R z S F C (ρ.push t) p := by
  simp only [Fb_code_d,fb_all_m,Formula.satisfies_forallMem_iff,Formula.satisfies_rename,fb_env_quant_l]
  rfl

theorem fb_code_mem_l (e : Extensional M) {B R z S F p : M.Domain} {n} (ρ : Env M n) (s t : Term n) :
    Fb_code_d M B R z S F (fb_atom_mem_m s t) ρ p ↔ Fb_mem_d M B R z S F p (s.eval ρ) (t.eval ρ) := by
  simp only [Fb_code_d,fb_atom_mem_m,fb_mem_sat_l M e,Definitional.Term.eval_rename,fb_env_term_l]
  rfl

theorem fb_code_eq_l (e : Extensional M) {B R z S F p : M.Domain} {n} (ρ : Env M n) (s t : Term n) :
    Fb_code_d M B R z S F (fb_atom_eq_m s t) ρ p ↔
      M.mem p B ∧ Fb_rel_d M F p (s.eval ρ) (t.eval ρ) := by
  simp only [Fb_code_d,fb_atom_eq_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    fb_rel_sat_l M e,Definitional.Term.eval_rename,fb_env_term_l]
  rfl

noncomputable def fb_at_m {n m} (C : Formula 1 n) (e : Fin n → Term m) (B R z S F p : Term m) : Formula 1 m :=
  (fb_code_m C).bind (Fin.cases p (Fin.cases z (Fin.cases R (Fin.cases B (Fin.cases F (Fin.cases S e))))))

theorem fb_at_delta_l {n m} (C : Formula 1 n) (e : Fin n → Term m) (B R z S F p : Term m) :
    (fb_at_m C e B R z S F p).IsDelta0 :=
  (fb_code_delta_l C).bind_l _

@[simp] theorem fb_at_closed_l {n m} (C : Formula 1 n) (e : Fin n → Term m) (B R z S F p : Term m)
    (c : C.FreeClosed) (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = [])
    (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hS : S.freeSupport = [])
    (hF : F.freeSupport = []) (hp : p.freeSupport = []) : (fb_at_m C e B R z S F p).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr (fb_code_closed_l C c)
  exact Fin.cases hp (Fin.cases hz (Fin.cases hR (Fin.cases hB (Fin.cases hF (Fin.cases hS he)))))

theorem fb_at_sat_l {n m} (C : Formula 1 n) (ρ : Env M m)
    (e : Fin n → Term m) (B R z S F p : Term m) :
    Formula.satisfies ρ (fb_at_m C e B R z S F p) ↔
      Fb_code_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (S.eval ρ) (F.eval ρ) (fb_code_m C)
        ⟨fun i => (e i).eval ρ,ρ.free⟩ (p.eval ρ) := by
  rw [fb_at_m,Formula.satisfies_bind]
  unfold Fb_code_d
  have he : Definitional.Env.substitute ρ
      (Fin.cases p (Fin.cases z (Fin.cases R (Fin.cases B (Fin.cases F (Fin.cases S e)))))) =
      fb_env_l ⟨fun i => (e i).eval ρ,ρ.free⟩ (B.eval ρ) (R.eval ρ) (z.eval ρ) (S.eval ρ) (F.eval ρ)
        (p.eval ρ) := by
    rw [Env.mk.injEq]
    refine ⟨funext ?_,rfl⟩
    exact Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <|
      Fin.cases rfl (fun _ => rfl)
  rw [he]

end YesMetaZFC.Model.Forcing.Internal
