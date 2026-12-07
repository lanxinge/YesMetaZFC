import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Model.FirstOrder.Parameters

section _merged_0_DeltaParameters
/-! # 用正反两个算术定义命名集合参数

每个定义只携带有限个旧参数。把几组参数放入同一上下文后，二者分别描述
成员与非成员；数域保持恒等，表示数值只需一个项。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure Code_m (P : SortContext τ) where
  pos : OpenFormula τ (N :: P)
  neg : OpenFormula τ (N :: P)
  pos_m : Positive_m pos
  neg_m : Positive_m neg

noncomputable def Code_m.defines_m {B : Structure.{0,0,0,u} τ} {P : SortContext τ} (c : Code_m P) (ν : Env B [] P)
    (X : Z2.num_l B → Prop) : Prop :=
  ∀ n, (c.pos.satisfies (ν.pushFree n) ↔ X n) ∧ (c.neg.satisfies (ν.pushFree n) ↔ ¬ X n)

noncomputable def Def_d (B : Structure.{0,0,0,u} τ) (X : Z2.num_l B → Prop) : Prop :=
  ∃ (P : SortContext τ) (c : Code_m P) (ν : Env B [] P), c.defines_m ν X

theorem inhabited_m (B : Structure.{0,0,0,u} τ) : Nonempty {X // Def_d B X} :=
  ⟨⟨fun _ => False, List.nil, ⟨.falsum, .truth, .bounded .falsum, .bounded .truth⟩, Env.empty,
    fun _ => ⟨Iff.rfl, iff_of_true trivial (fun h => h)⟩⟩⟩

noncomputable abbrev Expr_m (P : SortContext τ) : Logic.Arithmetic.Z2.sort_m → Type
  | .num => OpenTerm τ P N
  | .set => Code_m P

noncomputable abbrev Params_m (Γ P : SortContext τ) := {s : Logic.Arithmetic.Z2.sort_m} → Variable Γ s → Expr_m P s

variable {P Q Γ Δ : SortContext τ}

noncomputable def rename_m (r : VariableRenaming P Q) : {s : Logic.Arithmetic.Z2.sort_m} → Expr_m P s → Expr_m Q s
  | .num, t => t.renameFree r
  | .set, c => ⟨c.pos.renameFree (VariableRenaming.lift r), c.neg.renameFree (VariableRenaming.lift r),
    c.pos_m.rename_free_m _, c.neg_m.rename_free_m _⟩

noncomputable def wk_m (b : Params_m Γ P) : Params_m Γ (N :: P) := fun i => rename_m (VariableRenaming.weaken N) (b i)

noncomputable def cons_m {s : Logic.Arithmetic.Z2.sort_m} (x : Expr_m P s) (b : Params_m Γ P) : Params_m (s :: Γ) P
  | _, .here => x
  | _, .there v => b v

noncomputable def lift_m (b : Params_m Γ P) : Params_m (N :: Γ) (N :: P) := cons_m (s := N) (Term.fvar .here) (wk_m b)

noncomputable def term_m (b : Params_m Γ P) (f : Params_m Δ P) : {s : Logic.Arithmetic.Z2.sort_m} → Term τ Γ Δ s → Expr_m P s
  | _, .bvar v => b v
  | _, .fvar v => f v
  | _, .app Logic.Arithmetic.func_m.zero .nil => Logic.Arithmetic.Z2.zero_m
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => Logic.Arithmetic.Z2.succ_m (term_m b f t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons a .nil)) => Logic.Arithmetic.Z2.add_m (term_m b f t) (term_m b f a)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons a .nil)) => Logic.Arithmetic.Z2.mul_m (term_m b f t) (term_m b f a)

variable {M : Structure.{0,0,0,u} σ} {C F : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}} {hF : Nonempty {X // F X}}
local_alias "B" => Z2.set_structure_l M C hC
local_alias "A" => Z2.set_structure_l M F hF

noncomputable def Holds_d (ν : Env B [] P) : {s : Logic.Arithmetic.Z2.sort_m} → Expr_m P s → (A).Carrier s → Prop
  | .num, t, x => t.eval ν = x
  | .set, c, X => c.defines_m ν X.val

theorem rename_holds_m (r : VariableRenaming P Q) (η : Env B [] P) (ν : Env B [] Q)
    (same : ∀ {s} (i : Variable P s), ν.freeVal (r i) = η.freeVal i)
    {s} (e : Expr_m P s) (x : (A).Carrier s) (he : Holds_d η e x) : Holds_d ν (rename_m r e) x := by
  cases s with
  | num => exact (Env.term_rename_m r η ν same e).trans he
  | set =>
    intro n
    exact ⟨(Env.predicate_rename_m r η ν same e.pos n).trans (he n).1,
      (Env.predicate_rename_m r η ν same e.neg n).trans (he n).2⟩

noncomputable def Env_d (η : Env A Γ Δ) (ν : Env B [] P) (b : Params_m Γ P) (f : Params_m Δ P) : Prop :=
  (∀ {s} (i : Variable Γ s), Holds_d ν (b i) (η.boundVal i)) ∧
  (∀ {s} (i : Variable Δ s), Holds_d ν (f i) (η.freeVal i))

theorem term_holds_m {η : Env A Γ Δ} {ν : Env B [] P} {b : Params_m Γ P} {f : Params_m Δ P} (h : Env_d η ν b f) :
    ∀ {s} (t : Term τ Γ Δ s), Holds_d ν (term_m b f t) (t.eval η)
  | _, .bvar v => h.1 v
  | _, .fvar v => h.2 v
  | _, .app Logic.Arithmetic.func_m.zero .nil => rfl
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => congrArg (succ_l (ℳ := M)) (term_holds_m h t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons a .nil)) =>
    congr (congrArg (add_l (ℳ := M)) (term_holds_m h t)) (term_holds_m h a)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons a .nil)) =>
    congr (congrArg (mul_l (ℳ := M)) (term_holds_m h t)) (term_holds_m h a)

theorem wk_holds_m {ν : Env B [] P} {b : Params_m Γ P} {s} (i : Variable Γ s) {x : (A).Carrier s}
    (h : Holds_d ν (b i) x) (n : num_l M) : Holds_d (ν.pushFree (show (B).Carrier N from n)) (wk_m b i) x :=
  rename_holds_m (VariableRenaming.weaken N) ν _ (fun _ => rfl) _ x h

theorem bound_m {η : Env A Γ Δ} {ν : Env B [] P} {b : Params_m Γ P} {f : Params_m Δ P}
    (h : Env_d η ν b f) (n : num_l M) : Env_d (η.pushBound (show (A).Carrier N from n)) (ν.pushFree (show (B).Carrier N from n)) (lift_m b) (wk_m f) := by
  refine ⟨?_, fun i => wk_holds_m i (h.2 i) n⟩
  intro s i; cases i with | here => rfl | there i => exact wk_holds_m i (h.1 i) n

/-- 每个实际集参数由旧结构中的定义给出时，整个赋值可在共同的有限上下文中表示。 -/
theorem names_m {Δ : SortContext τ} (v : Assignment A Δ) (ok : ∀ i : Variable Δ S, Def_d B (v i).val) :
    ∃ (P : SortContext τ) (ν : Env B [] P) (f : Params_m Δ P), ∀ {s} (i : Variable Δ s), Holds_d ν (f i) (v i) := by
  induction Δ with
  | nil => exact ⟨List.nil, Env.empty, (fun i => nomatch i), fun i => nomatch i⟩
  | cons s Δ ih =>
    obtain_dep ⟨P, η, f, hf⟩ := ih (fun i => v (.there i)) (fun i => ok (.there i))
    cases s with
    | num =>
      refine ⟨N::P, η.pushFree (v .here), lift_m f, ?_⟩
      intro t i; cases i with | here => rfl | there i => exact wk_holds_m i (hf i) _
    | set =>
      obtain_dep ⟨Q, c, ν, hc⟩ := ok .here
      obtain_dep ⟨R, a, i, j, hi, hj⟩ := Env.merge_m η ν
      refine ⟨R, a, cons_m (s := S) (rename_m (s := S) j c) (fun k => rename_m i (f k)), ?_⟩
      intro t k
      cases k with
      | here => exact rename_holds_m j ν a hj (s := S) c (v .here) hc
      | there k => exact rename_holds_m i η a hi _ _ (hf k)

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
end _merged_0_DeltaParameters

section _merged_1_DeltaElimination
/-! # Δ₁ 集参数下的正反公式翻译

有界公式同时得到真、假两种正存在表示。成员原子使用实际集合的两个定义，
有界全称保留为有界全称；其反面只需一个失败索引。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {M : Structure.{0,0,0,u} σ} {C F : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}} {hF : Nonempty {X // F X}}
local_alias "B" => Z2.set_structure_l M C hC
local_alias "A" => Z2.set_structure_l M F hF
variable {P Γ Δ : SortContext τ} {b : Params_m Γ P} {f : Params_m Δ P}

private noncomputable def Pos (R : Env A Γ Δ → Prop) (b : Params_m Γ P) (f : Params_m Δ P) : Prop :=
  ∃ p : OpenFormula τ P, Positive_m p ∧ ∀ (η : Env A Γ Δ) (ν : Env B [] P), Env_d η ν b f → (p.satisfies ν ↔ R η)

private noncomputable abbrev Both (R : Env A Γ Δ → Prop) (b : Params_m Γ P) (f : Params_m Δ P) :=
  Pos (hC := hC) (hF := hF) R b f ∧ Pos (hC := hC) (hF := hF) (fun η => ¬ R η) b f

variable {R T : Env (Z2.set_structure_l M F hF) Γ Δ → Prop}

private theorem congr_m (a : Pos (hC := hC) (hF := hF) R b f) (e : ∀ η, R η ↔ T η) : Pos (hC := hC) (hF := hF) T b f := by
  obtain_dep ⟨p, hp, ep⟩ := a
  exact ⟨p, hp, fun η ν h => (ep η ν h).trans (e η)⟩

private theorem and_m (a : Pos (hC := hC) (hF := hF) R b f) (c : Pos (hC := hC) (hF := hF) T b f) :
    Pos (hC := hC) (hF := hF) (fun η => R η ∧ T η) b f := by
  obtain_dep ⟨p, hp, ep⟩ := a; obtain_dep ⟨q, hq, eq⟩ := c
  exact ⟨.conj p q, .conj hp hq, fun η ν h => and_congr (ep η ν h) (eq η ν h)⟩

private theorem or_m (a : Pos (hC := hC) (hF := hF) R b f) (c : Pos (hC := hC) (hF := hF) T b f) :
    Pos (hC := hC) (hF := hF) (fun η => R η ∨ T η) b f := by
  obtain_dep ⟨p, hp, ep⟩ := a; obtain_dep ⟨q, hq, eq⟩ := c
  exact ⟨.disj p q, .disj hp hq, fun η ν h => or_congr (ep η ν h) (eq η ν h)⟩

private theorem atom_m (p : OpenFormula τ P) (hp : Bounded_m p)
    (e : ∀ (η : Env A Γ Δ) (ν : Env B [] P), Env_d η ν b f → (p.satisfies ν ↔ R η)) : Both (hC := hC) (hF := hF) R b f :=
  ⟨⟨p, .bounded hp, e⟩, ⟨.neg p, .bounded (.neg hp), fun η ν h => not_congr (e η ν h)⟩⟩

private theorem ex_m {U : Env A (N :: Γ) Δ → Prop} (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∃ n : num_l M, U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain_dep ⟨p, hp, ep⟩ := a
  exact ⟨p.existsFreeTop N, hp.exists_free_m, fun η ν h =>
    (Formula.satisfies_existsFreeTop ν p).trans (exists_congr (fun n => ep _ _ (bound_m h n)))⟩

private theorem all_bound_m (t : Term τ Γ Δ N) {U : Env A (N :: Γ) Δ → Prop}
    (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∀ n : num_l M, Z2.lt_l (ℳ := A) n (t.eval η) → U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain_dep ⟨p, hp, ep⟩ := a
  refine ⟨all_lt_m (term_m b f t) p.abstractFreeTop, .all _ (hp.subst_m _ _), fun η ν h => ?_⟩
  rw [Internal.all_m, show (term_m b f t).eval ν = t.eval η from term_holds_m h t]
  exact forall_congr' (fun n => imp_congr Iff.rfl ((Formula.satisfies_abstractFreeTop ν n p).trans (ep _ _ (bound_m h n))))

private theorem ex_bound_m (t : Term τ Γ Δ N) {U : Env A (N :: Γ) Δ → Prop}
    (a : Pos (hC := hC) (hF := hF) U (lift_m b) (wk_m f)) :
    Pos (hC := hC) (hF := hF) (fun η => ∃ n : num_l M, Z2.lt_l (ℳ := A) n (t.eval η) ∧ U (η.pushBound (show (A).Carrier N from n))) b f := by
  obtain_dep ⟨p, hp, ep⟩ := a
  refine ⟨ex_lt_m (term_m b f t) p.abstractFreeTop, .ex (.conj (.bounded (.lt _ _)) (hp.subst_m _ _)), fun η ν h => ?_⟩
  rw [Internal.ex_m, show (term_m b f t).eval ν = t.eval η from term_holds_m h t]
  exact exists_congr (fun n => and_congr Iff.rfl ((Formula.satisfies_abstractFreeTop ν n p).trans (ep _ _ (bound_m h n))))

private theorem bounded_m {φ : Formula τ Γ Δ} (hφ : Bounded_m φ) (b : Params_m Γ P) (f : Params_m Δ P) :
    Both (hC := hC) (hF := hF) (fun η : Env A Γ Δ => φ.satisfies η) b f := by
  classical
  induction hφ generalizing P with
  | falsum => exact atom_m .falsum .falsum (fun _ _ _ => Iff.rfl)
  | truth => exact atom_m .truth .truth (fun _ _ _ => Iff.rfl)
  | eq t s =>
    apply atom_m (.equal (term_m b f t) (term_m b f s)) (.eq _ _)
    intro η ν e
    exact Iff.of_eq (congr (congrArg Eq (term_holds_m e t)) (term_holds_m e s))
  | le t s =>
    apply atom_m (Logic.Arithmetic.Z2.le_m (term_m b f t) (term_m b f s)) (.le _ _)
    intro η ν e
    simp only [Z2.le_sat_m, show (term_m b f t).eval ν = t.eval η from term_holds_m e t,
      show (term_m b f s).eval ν = s.eval η from term_holds_m e s] <;> rfl
  | lt t s =>
    apply atom_m (Logic.Arithmetic.Z2.lt_m (term_m b f t) (term_m b f s)) (.lt _ _)
    intro η ν e
    simp only [Z2.lt_sat_m, show (term_m b f t).eval ν = t.eval η from term_holds_m e t,
      show (term_m b f s).eval ν = s.eval η from term_holds_m e s] <;> rfl
  | mem t X =>
    let c := term_m b f X
    let z := term_m b f t
    refine ⟨⟨c.pos.instantiateFreeTop z, c.pos_m.subst_m _ _, fun η ν e => ?_⟩,
      ⟨c.neg.instantiateFreeTop z, c.neg_m.subst_m _ _, fun η ν e => ?_⟩⟩
    · rw [Formula.satisfies_instantiateFreeTop, show z.eval ν = t.eval η from term_holds_m e t]
      exact (term_holds_m e X (t.eval η)).1
    · rw [Formula.satisfies_instantiateFreeTop, show z.eval ν = t.eval η from term_holds_m e t]
      exact (term_holds_m e X (t.eval η)).2
  | neg _ ih =>
    obtain_dep ⟨a, na⟩ := ih b f
    exact ⟨na, congr_m a (fun _ => Classical.not_not.symm)⟩
  | conj _ _ ih jh =>
    obtain_dep ⟨a, na⟩ := ih b f; obtain_dep ⟨c, nc⟩ := jh b f
    exact ⟨and_m a c, congr_m (or_m na nc) (fun _ => Classical.not_and_iff_not_or_not.symm)⟩
  | disj _ _ ih jh =>
    obtain_dep ⟨a, na⟩ := ih b f; obtain_dep ⟨c, nc⟩ := jh b f
    exact ⟨or_m a c, congr_m (and_m na nc) (fun _ => not_or.symm)⟩
  | @imp _ _ p q _ _ ih jh =>
    obtain_dep ⟨a, na⟩ := ih b f; obtain_dep ⟨c, nc⟩ := jh b f
    exact ⟨congr_m (or_m na c) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h]),
      congr_m (and_m a nc) (fun _ => Classical.not_imp.symm)⟩
  | @iff _ _ p q _ _ ih jh =>
    obtain_dep ⟨a, na⟩ := ih b f; obtain_dep ⟨c, nc⟩ := jh b f
    exact ⟨congr_m (or_m (and_m a c) (and_m na nc)) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h]),
      congr_m (or_m (and_m a nc) (and_m na c)) (fun η => by by_cases h : p.satisfies η <;> simp [Formula.satisfies, h])⟩
  | all t _ ih =>
    obtain_dep ⟨a, na⟩ := ih (lift_m b) (wk_m f)
    refine ⟨congr_m (all_bound_m t a) (fun η => (Internal.all_m η t _).symm),
      congr_m (ex_bound_m t na) (fun η => ?_)⟩
    refine Iff.trans ?_ (not_congr (Internal.all_m η t _)).symm
    refine Iff.trans ?_ Classical.not_forall.symm
    exact exists_congr (fun _ => Classical.not_imp.symm)
  | ex t _ ih =>
    obtain_dep ⟨a, na⟩ := ih (lift_m b) (wk_m f)
    refine ⟨congr_m (ex_bound_m t a) (fun η => (Internal.ex_m η t _).symm),
      congr_m (all_bound_m t na) (fun η => ?_)⟩
    refine Iff.trans ?_ (not_congr (Internal.ex_m η t _)).symm
    simp only [not_exists, not_and] <;> rfl

/-- Σ⁰₁ 取真定义，Π⁰₁ 取假定义，两者都能用旧集域中的一个正存在公式表示。 -/
theorem prefix_m {q : Bool} {φ : Formula τ Γ Δ} (hφ : Prefix_m q φ) (b : Params_m Γ P) (f : Params_m Δ P) :
    ∃ p : OpenFormula τ P, Positive_m p ∧ ∀ (η : Env A Γ Δ) (ν : Env B [] P),
      Env_d η ν b f → (p.satisfies ν ↔ if q then φ.satisfies η else ¬φ.satisfies η) := by
  change Pos (hC := hC) (hF := hF) _ b f
  induction hφ generalizing P with
  | @bounded _ _ q _ h => cases q with | true => exact (bounded_m h b f).1 | false => exact (bounded_m h b f).2
  | ex _ ih => exact ex_m (ih (lift_m b) (wk_m f))
  | all _ ih =>
    apply congr_m (ex_m (ih (lift_m b) (wk_m f)))
    intro η
    simp only [Bool.false_eq_true, ite_false, Formula.satisfies, Classical.not_forall] <;> rfl

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
end _merged_1_DeltaElimination
