import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Model.FirstOrder.Parameters

/-! # 用正反两个算术定义命名集合参数

每个定义只携带有限个旧参数。把几组参数放入同一上下文后，二者分别描述
成员与非成员；数域保持恒等，表示数值只需一个项。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set

structure Code_m (P : SortContext τ) where
  pos : OpenFormula τ (N :: P)
  neg : OpenFormula τ (N :: P)
  pos_m : Positive_m pos
  neg_m : Positive_m neg

def Code_m.defines_m {B : Structure.{0,0,0,u} τ} {P : SortContext τ} (c : Code_m P) (ν : Env B [] P)
    (X : Z2.num_l B → Prop) : Prop :=
  ∀ n, (c.pos.satisfies (ν.pushFree n) ↔ X n) ∧ (c.neg.satisfies (ν.pushFree n) ↔ ¬ X n)

def Def_d (B : Structure.{0,0,0,u} τ) (X : Z2.num_l B → Prop) : Prop :=
  ∃ (P : SortContext τ) (c : Code_m P) (ν : Env B [] P), c.defines_m ν X

theorem inhabited_m (B : Structure.{0,0,0,u} τ) : Nonempty {X // Def_d B X} :=
  ⟨⟨fun _ => False, List.nil, ⟨.falsum, .truth, .bounded .falsum, .bounded .truth⟩, Env.empty,
    fun _ => ⟨Iff.rfl, iff_of_true trivial (fun h => h)⟩⟩⟩

abbrev Expr_m (P : SortContext τ) : Logic.Arithmetic.Z2.sort_m → Type
  | .num => OpenTerm τ P N
  | .set => Code_m P

abbrev Params_m (Γ P : SortContext τ) := {s : Logic.Arithmetic.Z2.sort_m} → Variable Γ s → Expr_m P s

variable {P Q Γ Δ : SortContext τ}

def rename_m (r : VariableRenaming P Q) : {s : Logic.Arithmetic.Z2.sort_m} → Expr_m P s → Expr_m Q s
  | .num, t => t.renameFree r
  | .set, c => ⟨c.pos.renameFree (VariableRenaming.lift r), c.neg.renameFree (VariableRenaming.lift r),
    c.pos_m.rename_free_m _, c.neg_m.rename_free_m _⟩

def wk_m (b : Params_m Γ P) : Params_m Γ (N :: P) := fun i => rename_m (VariableRenaming.weaken N) (b i)

def cons_m {s : Logic.Arithmetic.Z2.sort_m} (x : Expr_m P s) (b : Params_m Γ P) : Params_m (s :: Γ) P
  | _, .here => x
  | _, .there v => b v

def lift_m (b : Params_m Γ P) : Params_m (N :: Γ) (N :: P) := cons_m (s := N) (Term.fvar .here) (wk_m b)

def term_m (b : Params_m Γ P) (f : Params_m Δ P) : {s : Logic.Arithmetic.Z2.sort_m} → Term τ Γ Δ s → Expr_m P s
  | _, .bvar v => b v
  | _, .fvar v => f v
  | _, .app Logic.Arithmetic.func_m.zero .nil => Logic.Arithmetic.Z2.zero_m
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) => Logic.Arithmetic.Z2.succ_m (term_m b f t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons a .nil)) => Logic.Arithmetic.Z2.add_m (term_m b f t) (term_m b f a)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons a .nil)) => Logic.Arithmetic.Z2.mul_m (term_m b f t) (term_m b f a)

variable {M : Structure.{0,0,0,u} σ} {C F : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}} {hF : Nonempty {X // F X}}
local notation "B" => Z2.set_structure_l M C hC
local notation "A" => Z2.set_structure_l M F hF

def Holds_d (ν : Env B [] P) : {s : Logic.Arithmetic.Z2.sort_m} → Expr_m P s → (A).Carrier s → Prop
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

def Env_d (η : Env A Γ Δ) (ν : Env B [] P) (b : Params_m Γ P) (f : Params_m Δ P) : Prop :=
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
    obtain ⟨P, η, f, hf⟩ := ih (fun i => v (.there i)) (fun i => ok (.there i))
    cases s with
    | num =>
      refine ⟨N::P, η.pushFree (v .here), lift_m f, ?_⟩
      intro t i; cases i with | here => rfl | there i => exact wk_holds_m i (hf i) _
    | set =>
      obtain ⟨Q, c, ν, hc⟩ := ok .here
      obtain ⟨R, a, i, j, hi, hj⟩ := Env.merge_m η ν
      refine ⟨R, a, cons_m (s := S) (rename_m (s := S) j c) (fun k => rename_m i (f k)), ?_⟩
      intro t k
      cases k with
      | here => exact rename_holds_m j ν a hj (s := S) c (v .here) hc
      | there k => exact rename_holds_m i η a hi _ _ (hf k)

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
