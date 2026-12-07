import YesMetaZFC.Logic.Arithmetic.Syntax
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatPacketRoundtrip

/-! # 算术类型枚举使用的有限公式码 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic.TypeSyntax
open Logic FirstOrder Logic.Arithmetic
open Logic.FirstOrder.FormalSystem.ProofT.NatPacket
set_option autoImplicit false
local_alias "σ₀" => Logic.Arithmetic.signature_m

private noncomputable def var_m : (Γ : SortContext σ₀) → Nat → Option (Variable Γ .num)
  | [], _ => none
  | .num :: _, 0 => some .here
  | .num :: Γ, n + 1 => (var_m Γ n).map Variable.there

private theorem var_index_m {Γ : SortContext σ₀} (v : Variable Γ .num) :
    var_m Γ v.index = some v := by
  induction Γ with
  | nil => cases v
  | cons s Γ ih =>
    cases s
    cases v with
    | here => rfl
    | there v => exact congrArg (Option.map Variable.there) (ih v)

private noncomputable def func_code_m : func_m → Nat
  | .zero => 2
  | .succ => 3
  | .add => 4
  | .mul => 5

mutual
private noncomputable def term_code_m {Γ Δ : SortContext σ₀} : {s : sort_m} →
    Term σ₀ Γ Δ s → Tree
  | _, .bvar v => .node 0 [leaf v.index]
  | _, .fvar v => .node 1 [leaf v.index]
  | _, .app f a => .node (func_code_m f) (args_code_m a)

private noncomputable def args_code_m {Γ Δ U : SortContext σ₀} : Arguments σ₀ Γ Δ U → List Tree
  | .nil => []
  | .cons t a => term_code_m t :: args_code_m a
end

private noncomputable def func_read_m : Nat → Option func_m
  | 2 => some .zero
  | 3 => some .succ
  | 4 => some .add
  | 5 => some .mul
  | _ => none

private noncomputable def term_num_m {Γ Δ : SortContext σ₀} : {s : sort_m} →
    Term σ₀ Γ Δ s → Term σ₀ Γ Δ .num
  | .num, t => t

private noncomputable def num_term_m {Γ Δ : SortContext σ₀} (s : sort_m) :
    Term σ₀ Γ Δ .num → Term σ₀ Γ Δ s :=
  match s with | .num => id

mutual
private noncomputable def term_read_m (Γ Δ : SortContext σ₀) (t : Tree) : Option (Term σ₀ Γ Δ .num) :=
  match t with
  | .node 0 [v] => do return .bvar (← var_m Γ (← scalar v))
  | .node 1 [v] => do return .fvar (← var_m Δ (← scalar v))
  | .node tag ts => do
    let f ← func_read_m tag
    let a ← args_read_m Γ Δ ((σ₀).funcDomain f) ts
    return term_num_m (.app f a)
termination_by sizeOf t

private noncomputable def args_read_m (Γ Δ U : SortContext σ₀) (ts : List Tree) :
    Option (Arguments σ₀ Γ Δ U) :=
  match U, ts with
  | [], [] => some .nil
  | s :: U, t :: ts => do return .cons (num_term_m s (← term_read_m Γ Δ t)) (← args_read_m Γ Δ U ts)
  | _, _ => none
termination_by sizeOf ts
end

mutual
private theorem term_roundtrip_m {Γ Δ : SortContext σ₀} {s : sort_m} (t : Term σ₀ Γ Δ s) :
    term_read_m Γ Δ (term_code_m t) = some (term_num_m t) := by
  match t with
  | .bvar v | .fvar v =>
    cases s
    simp [term_code_m, term_read_m, scalar, leaf, term_num_m, var_index_m v]
  | .app f a =>
    have e := args_roundtrip_m a
    cases f <;> simp [term_code_m, func_code_m, func_read_m, term_read_m, term_num_m, e]
termination_by structural t

private theorem args_roundtrip_m {Γ Δ U : SortContext σ₀} (a : Arguments σ₀ Γ Δ U) :
    args_read_m Γ Δ U (args_code_m a) = some a := by
  match a with
  | .nil => rw [args_code_m, args_read_m]
  | .cons (sort := s) t a =>
    have h := term_roundtrip_m t
    have e := args_roundtrip_m a
    cases s
    rw [args_code_m, args_read_m]
    simp [h, term_num_m, num_term_m, e]
termination_by structural a
end

private noncomputable def form_code_m {Γ Δ : SortContext σ₀} : Formula σ₀ Γ Δ → Tree
  | .falsum => .node 0 []
  | .truth => .node 1 []
  | .equal a b => .node 3 [term_code_m a, term_code_m b]
  | .rel r _ => nomatch r
  | .neg φ => .node 4 [form_code_m φ]
  | .conj φ ψ => .node 5 [form_code_m φ, form_code_m ψ]
  | .disj φ ψ => .node 6 [form_code_m φ, form_code_m ψ]
  | .imp φ ψ => .node 7 [form_code_m φ, form_code_m ψ]
  | .iff φ ψ => .node 8 [form_code_m φ, form_code_m ψ]
  | .forallE _ φ => .node 9 [form_code_m φ]
  | .existsE _ φ => .node 10 [form_code_m φ]

private noncomputable def form_read_m (Γ Δ : SortContext σ₀) (t : Tree) : Option (Formula σ₀ Γ Δ) :=
  match t with
  | .node 0 [] => some .falsum
  | .node 1 [] => some .truth
  | .node 3 [a,b] => do return .equal (← term_read_m Γ Δ a) (← term_read_m Γ Δ b)
  | .node 4 [φ] => do return .neg (← form_read_m Γ Δ φ)
  | .node 5 [φ,ψ] => do return .conj (← form_read_m Γ Δ φ) (← form_read_m Γ Δ ψ)
  | .node 6 [φ,ψ] => do return .disj (← form_read_m Γ Δ φ) (← form_read_m Γ Δ ψ)
  | .node 7 [φ,ψ] => do return .imp (← form_read_m Γ Δ φ) (← form_read_m Γ Δ ψ)
  | .node 8 [φ,ψ] => do return .iff (← form_read_m Γ Δ φ) (← form_read_m Γ Δ ψ)
  | .node 9 [φ] => do return .forallE .num (← form_read_m (.num :: Γ) Δ φ)
  | .node 10 [φ] => do return .existsE .num (← form_read_m (.num :: Γ) Δ φ)
  | _ => none
termination_by sizeOf t

private theorem form_roundtrip_m {Γ Δ : SortContext σ₀} (φ : Formula σ₀ Γ Δ) :
    form_read_m Γ Δ (form_code_m φ) = some φ := by
  induction φ with
  | rel r _ => cases r
  | @equal Γ Δ s a b => cases s; simp [form_code_m, form_read_m, term_roundtrip_m, term_num_m]
  | forallE s φ h | existsE s φ h => cases s; simp [form_code_m, form_read_m, h]
  | falsum | truth => simp [form_code_m, form_read_m]
  | neg φ h => simp [form_code_m, form_read_m, h]
  | conj φ ψ h j | disj φ ψ h j | imp φ ψ h j | iff φ ψ h j =>
    simp [form_code_m, form_read_m, h, j]

noncomputable def encode_m {Γ Δ : SortContext σ₀} (φ : Formula σ₀ Γ Δ) : Nat :=
  encode (form_code_m φ)

noncomputable def decode_m (Γ Δ : SortContext σ₀) (n : Nat) : Option (Formula σ₀ Γ Δ) :=
  (decode n).bind (form_read_m Γ Δ)

theorem roundtrip_m {Γ Δ : SortContext σ₀} (φ : Formula σ₀ Γ Δ) :
    decode_m Γ Δ (encode_m φ) = some φ := by
  simp [decode_m, encode_m, decode_encode, form_roundtrip_m]

end YesMetaZFC.Model.SetTheory.OmegaArithmetic.TypeSyntax
