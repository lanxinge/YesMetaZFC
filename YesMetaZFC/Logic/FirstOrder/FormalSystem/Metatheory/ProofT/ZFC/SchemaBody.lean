import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.AxiomEncode
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaTerm
import YesMetaZFC.Tactic.ObtainDep
/-!
# 模式正文的完整递归识别

成功识别恰好对应一个作用域正确、自由闭合的 Project 正文，并保持原始树。
本层证明宿主递归的可靠性、完备性和拒绝边界；统一对象图的正负表示见 SchemaBodyDerives。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaBody
open Nonlogical.BasicSetTheory NatPacket
open _root_.YesMetaZFC.SetTheory.Definitional
set_option autoImplicit false

theorem term_decode_spec {depth : Nat} {input : Tree} {result : Project.Term depth}
    (h : ProjectDecode.term depth input = some result) :
    result.freeSupport = [] ∧ ProjectEncode.term result = input := by
  have hCheck : SchemaTerm.check depth input = true := by
    unfold SchemaTerm.check
    rw [h]
    rfl
  obtain ⟨index, hIndex, rfl⟩ := (SchemaTerm.check_eq_true_iff depth input).mp hCheck
  change (if h : index < depth then some (.bound ⟨index, h⟩) else none) = some result at h
  rw [dite_eq_left hIndex] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- 成功解码自动给出完整自由闭性，且重新编码逐节点恢复原始树。 -/
theorem decode_spec (depth : Nat) (input : Tree) :
    ∀ result, ProjectDecode.formula depth input = some result →
      result.FreeClosed ∧ ProjectEncode.formula result = input := by
  intro result h
  obtain ⟨k, xs⟩ := input
  match k with
  | 0 | 1 =>
    cases xs <;> cases h
    exact ⟨by simp only [Formula.FreeClosed] , rfl⟩
  | 2 | 3 | 11 =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
    obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨y, hy, e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    obtain ⟨hl, rfl⟩ := term_decode_spec hx
    obtain ⟨hr, rfl⟩ := term_decode_spec hy
    constructor
    · simpa [Project.Formula.extensionalEq, Project.Formula.subset, Formula.FreeClosed] using And.intro hl hr
    · rfl
  | 4 | 9 | 10 =>
    rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
    obtain_dep ⟨x, hx, e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    obtain ⟨hc, rfl⟩ := decode_spec _ p x hx
    exact ⟨hc, rfl⟩
  | 5 | 6 | 7 | 8 =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
    obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨y, hy, e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    obtain ⟨hl, rfl⟩ := decode_spec depth l x hx
    obtain ⟨hr, rfl⟩ := decode_spec depth r y hy
    exact ⟨And.intro hl hr, rfl⟩
  | _ + 12 => cases h
termination_by structural input

theorem decode_eq_some_iff (depth : Nat) (input : Tree) (result : Project.Formula 1 depth) :
    ProjectDecode.formula depth input = some result ↔
      result.FreeClosed ∧ ProjectEncode.formula result = input := by
  constructor
  · balance [decode_spec]
  · rintro ⟨hClosed, rfl⟩
    exact ProjectEncode.formula_roundtrip result hClosed

/-- 识别实际解码器的成功；没有外部深度或长度截断。 -/
noncomputable def check (depth : Nat) (input : Tree) : Bool := (ProjectDecode.formula depth input).isSome

-- 构造子不影响成功性，逐项读取的成功条件只取决于各个子项。
theorem unary_isSome {α β : Type} (input : Option α) (build : α → β) :
    (input.bind (fun value => some (build value))).isSome = input.isSome := by
  cases input <;> rfl

theorem binary_isSome {α β γ : Type}
    (left : Option α) (right : Option β) (build : α → β → γ) :
    (left.bind (fun l => right.bind (fun r => some (build l r)))).isSome =
      (left.isSome && right.isSome) := by
  cases left <;> cases right <;> rfl

theorem check_eq_true_iff (depth : Nat) (input : Tree) :
    check depth input = true ↔
      ∃ body : Project.Formula 1 depth, body.FreeClosed ∧ ProjectEncode.formula body = input := by
  constructor
  · intro hCheck
    cases h : ProjectDecode.formula depth input with
    | none => simp [check, h] at hCheck
    | some body => exact ⟨body, (decode_eq_some_iff depth input body).mp h⟩
  · rintro ⟨body, hClosed, hCode⟩
    unfold check
    rw [(decode_eq_some_iff depth input body).mpr ⟨hClosed, hCode⟩]
    rfl

theorem check_eq_false_iff (depth : Nat) (input : Tree) :
    check depth input = false ↔
      ∀ body : Project.Formula 1 depth, body.FreeClosed → ProjectEncode.formula body ≠ input := by
  have h := not_congr (check_eq_true_iff depth input)
  simpa only [Bool.not_eq_true, not_exists, not_and] using h

/-- 实际一元模式解码器的闭性检查不会额外拒绝已识别正文。 -/
theorem unarySchema_isSome (parameterCount : Nat) (input : Tree) :
    (ProjectDecode.unarySchema parameterCount input).isSome = check (parameterCount + 1) input := by
  unfold ProjectDecode.unarySchema check
  cases h : ProjectDecode.formula (parameterCount + 1) input with
  | none => rfl
  | some body =>
      simp only [bind, Option.bind_some, dite_eq_left (decode_spec _ _ _ h).1, Option.isSome_some]

/-- 二元模式也恰好使用同一个递归识别器，仅源作用域相差一个主变量。 -/
theorem binarySchema_isSome (parameterCount : Nat) (input : Tree) :
    (ProjectDecode.binarySchema parameterCount input).isSome = check (parameterCount + 2) input := by
  unfold ProjectDecode.binarySchema check
  cases h : ProjectDecode.formula (parameterCount + 2) input with
  | none => rfl
  | some body =>
      simp only [bind, Option.bind_some, dite_eq_left (decode_spec _ _ _ h).1, Option.isSome_some]

/-- 直接恢复当前类型安全内核的 AST，闭性证明来自实际解码结果。 -/
noncomputable def intrinsic (depth : Nat) (input : Tree) :
    Option (SetFormula (QuineEncoding.project_bound_context depth) []) :=
  match h : ProjectDecode.formula depth input with
  | none => none
  | some body => some (QuineEncoding.project_formula body (decode_spec _ _ _ h).1)

theorem intrinsic_of_decode (depth : Nat) (input : Tree) (body : Project.Formula 1 depth)
    (h : ProjectDecode.formula depth input = some body) :
    intrinsic depth input = some (QuineEncoding.project_formula body (decode_spec _ _ _ h).1) := by
  unfold intrinsic
  split
  · rename_i hNone
    rw [hNone] at h
    cases h
  · rename_i decoded hDecoded
    cases Option.some.inj (hDecoded.symm.trans h)
    rfl

theorem intrinsic_encode (depth : Nat) (body : Project.Formula 1 depth)
    (hClosed : body.FreeClosed) :
    intrinsic depth (ProjectEncode.formula body) = some (QuineEncoding.project_formula body hClosed) := by
  balance [intrinsic_of_decode, ProjectEncode.formula_roundtrip]

theorem intrinsic_isSome (depth : Nat) (input : Tree) :
    (intrinsic depth input).isSome = check depth input := by
  unfold intrinsic check
  split <;> simp_all only [Option.isSome_none, Option.isSome_some]

theorem intrinsic_eq_none_iff (depth : Nat) (input : Tree) :
    intrinsic depth input = none ↔ ProjectDecode.formula depth input = none := by
  have h := Iff.of_eq (congrArg (fun value => value = false) (intrinsic_isSome depth input))
  simpa only [check, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaBody
