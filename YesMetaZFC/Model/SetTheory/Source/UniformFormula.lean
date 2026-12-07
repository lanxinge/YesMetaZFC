import YesMetaZFC.Model.SetTheory.Source.UniformSchema

/-! # 固定定义域预算的统一化公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 全称闭合前面的有限个参数，保留最后一个指定的检查名参数。 -/
noncomputable def co_close_params_m : (n : Nat) → Formula 1 (n+1) → Formula 1 1
  | 0, φ => φ
  | n+1, φ => co_close_params_m n (.forallE φ)

theorem co_close_params_closed_l {n} (φ : Formula 1 (n+1)) (h : φ.FreeClosed) :
    (co_close_params_m n φ).FreeClosed := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.forallE φ) h

theorem co_close_params_sat_l {n} (φ : Formula 1 (n+1)) (ρ : Env M 1) :
    Formula.satisfies ρ (co_close_params_m n φ) ↔
      ∀ η : Env M (n+1), η.free = ρ.free → η.bound (Fin.last n) = ρ.bound 0 → Formula.satisfies η φ := by
  induction n with
  | zero =>
    refine ⟨fun h η f q => ?_,fun h => h ρ rfl rfl⟩
    have e : η = ρ := Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases q (fun i => Fin.elim0 i)),f⟩
    exact e.symm ▸ h
  | succ n ih =>
    rw [co_close_params_m,ih]
    constructor
    · intro h η f q
      let ξ : Env M (n+1) := ⟨fun i => η.bound i.succ,η.free⟩
      have e : ξ.push (η.bound 0) = η := Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
      exact e ▸ (Formula.satisfies_forall_iff ξ φ).mp (h ξ f q) (η.bound 0)
    · intro h ξ f q
      exact (Formula.satisfies_forall_iff ξ φ).mpr fun x => h (ξ.push x) f q

noncomputable def co_uniform_m {n d} (φ : BinarySchema n) (e : Fin n → Term d) (κ : Term d) : Formula 1 d :=
  .forallE (.imp (Formula.subset .newest κ.weaken)
    (.imp (Formula.forallMem .newest (.existsE
      (binary_pred_m φ (fun i => (e i).weaken.weaken.weaken) (.bound 1) .newest)))
      (.existsE (.existsE (.conj (fn0_m (.bound 2) .newest (.bound 1))
        (.forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
          (binary_pred_m φ (fun i => (e i).weaken.weaken.weaken.weaken.weaken) (.bound 1) .newest)))))))))

private theorem co_uniform_closed_l {n d} (φ : BinarySchema n) (e : Fin n → Term d) (κ : Term d)
    (he : ∀ i, (e i).freeSupport = []) (hk : κ.freeSupport = []) : (co_uniform_m φ e κ).FreeClosed := by
  simp -implicitDefEqProofs [co_uniform_m,Definitional.Formula.FreeClosed,he,hk]

theorem co_uniform_sat_l (ext : Extensional M) {n d} (φ : BinarySchema n) (e : Fin n → Term d)
    (κ : Term d) (ρ : Env M d) : Formula.satisfies ρ (co_uniform_m φ e κ) ↔
      let η : Env M n := ⟨fun i => (e i).eval ρ,ρ.free⟩
      ∀ A, M.MemberSubset A (κ.eval ρ) → (∀ x, M.mem x A → ∃ y, φ.denote η x y) →
        ∃ B C, Fn0_d A C B ∧ ∀ x y, Rd_entry_d x y B → φ.denote η x y := by
  simp only [schema_read, co_uniform_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,fn0_sat_l ext,
    rd_entry0_sat_l ext,binary_pred_sat_l,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  rfl

/-- 闭合所有定义参数，临界载体保留为唯一检查名坐标。 -/
noncomputable def co_large_uniform_m {n} (φ : BinarySchema n) : Formula 1 1 :=
  co_close_params_m n (co_uniform_m φ (fun i => .bound i.castSucc) (.bound (Fin.last n)))

theorem co_large_uniform_closed_l {n} (φ : BinarySchema n) : (co_large_uniform_m φ).FreeClosed :=
  co_close_params_closed_l _ (co_uniform_closed_l φ _ _ (fun _ => rfl) rfl)

theorem co_large_uniform_decode_l (ext : Extensional M) (κ b : M.Domain)
    (sat : ∀ {n} (φ : BinarySchema n), Formula.satisfies (⟨fun _ => κ,fun _ => b⟩ : Env M 1) (co_large_uniform_m φ)) :
    Sc_uniform_schema_d M κ := by
  intro n φ ρ
  let η : Env M (n+1) := ⟨Fin.lastCases κ ρ.bound,fun _ => b⟩
  let ζ : Env M (n+1) := ⟨η.bound,ρ.free⟩
  let e (i : Fin n) : Term (n+1) := .bound i.castSucc
  let t : Term (n+1) := .bound (Fin.last n)
  have ht : η.bound (Fin.last n) = κ := by simp only [η,Fin.lastCases_last]
  have h := (co_close_params_sat_l (co_uniform_m φ e t) ⟨fun _ => κ,fun _ => b⟩).mp (sat φ) η rfl ht
  have q := (Formula.closed_env_l _ (co_uniform_closed_l φ e t (fun _ => rfl) rfl)
    (show η.bound = ζ.bound from rfl)).mp h
  simpa only [e,t,ζ,η,Term.eval_bound,Fin.lastCases_castSucc,Fin.lastCases_last] using
    (co_uniform_sat_l ext φ e t ζ).mp q

noncomputable def co_ordinal_uniform_s {n} (φ : BinarySchema n) : Sentence :=
  ⟨.forallE (.imp (Formula.isOrdinal .newest) (co_large_uniform_m φ)),
    ⟨Formula.isOrdinal_freeClosed .newest rfl,co_large_uniform_closed_l φ⟩⟩

/-- 对截面中的每个序数，读取任意实际参数的有界选择。 -/
theorem co_ordinal_uniform_decode_l (ext : Extensional M) {κ : M.Domain} (oκ : M.IsOrdinal κ)
    (sat : ∀ {n} (φ : BinarySchema n), M.SatisfiesSentence (co_ordinal_uniform_s φ)) : Sc_uniform_schema_d M κ := by
  refine co_large_uniform_decode_l ext κ κ (fun {_} φ => ?_)
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  have h := (Structure.satisfiesSentence_iff M _).mp (sat φ) ρ.free
  have q := (Formula.satisfies_forall_iff ρ _).mp h κ
  have yes := (Formula.satisfies_imp_iff (ρ.push κ) ..).mp q ((Formula.satisfies_isOrdinal_iff (ρ.push κ) .newest).mpr oκ)
  exact (Formula.closed_env_l _ (co_large_uniform_closed_l φ) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))).mp yes

end YesMetaZFC.SetTheory.Pmax
