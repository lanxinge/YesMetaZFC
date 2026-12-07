import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaEnvelope
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeBounds
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaKernelJoin
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketNumeric
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectRawTreeBounds

section _merged_0_SchemaEnvelopeLink
/-! # 暴露参数与正文槽位的模式外壳等式 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaEnvelope
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation ProofCode
open _root_.YesMetaZFC.Automation ObjectHorn ObjectCodeBounds
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def link {bound free : SetContext} (tag : Nat) (input count body : SetTerm bound free) : SetFormula bound free :=
  input ≐ₘ (pattern tag).term count body

@[simp] theorem link_substituteMapped {sb sf tb tf : SetContext} (tag : Nat)
    (input count body : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (link tag input count body).substituteMapped bs fs = link tag
      (input.substituteMapped bs fs) (count.substituteMapped bs fs) (body.substituteMapped bs fs) := by
  simp [link, Formula.substituteMapped]

theorem link_positive (tag input count body : Nat) (h : input = (pattern tag).eval count body) :
    Derives intrinsic_zfc_theory [] (link tag (numₘ(input)) (numₘ(count)) (numₘ(body) : Code)) := by
  rw [h]
  exact Metatheory.Derives.equality_symm ((pattern tag).evaluate intrinsic_zfc_certificate_core count body)

theorem link_negative (tag input count body : Nat) (h : input ≠ (pattern tag).eval count body) :
    Derives intrinsic_zfc_theory [] (¬ₘ link tag (numₘ(input)) (numₘ(count)) (numₘ(body) : Code)) := by
  apply FirstOrder.Derives.neg_intro
  exact FirstOrder.Derives.neg_elim
    (Metatheory.Derives.equality_trans (FirstOrder.Derives.assumption List.mem_cons_self)
      (FirstOrder.Derives.context_weaken_cons ((pattern tag).evaluate intrinsic_zfc_certificate_core count body)))
    (FirstOrder.Derives.context_weaken_cons (intrinsic_zfc_certificate_core.numeral_ne h))

theorem count_le (tag count : Nat) (body : Tree) : count ≤ treeValue (.node tag [leaf count, body]) := by
  have hCount : count ≤ treeValue (leaf count) :=
    Nat.le_trans (left_le_godel_pair_value count 1) (Nat.le_succ _)
  rw [treeValue_node]
  exact Nat.le_trans hCount (node_field_le tag [treeValue (leaf count), treeValue body] _ (by simp))

theorem body_le (tag count : Nat) (body : Tree) : treeValue body ≤ treeValue (.node tag [leaf count, body]) := by
  rw [treeValue_node]
  exact node_field_le tag [treeValue (leaf count), treeValue body] _ (by simp)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaEnvelope
end _merged_0_SchemaEnvelopeLink

section _merged_1_SchemaPacketData
/-! # 实际 ZFC 两种模式证书包的端到端计算规格 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectArithmeticTerm
set_option autoImplicit false

noncomputable def entries : List (Nat × SchemaTemplate.Kind) := [(8, .separation), (9, .collection)]

noncomputable def runBranch (tag : Nat) (kind : SchemaTemplate.Kind) (packet : Nat) : Option Tree := do
  let input ← NatPacket.decode packet
  let (count, body) ← SchemaEnvelope.decode tag input
  SchemaKernelJoin.run kind count body

theorem branch_spec (tag : Nat) (kind : SchemaTemplate.Kind) (packet : Nat) (output : Tree) :
    runBranch tag kind packet = some output ↔ ∃ count body,
      NatPacket.decode packet = some (.node tag [leaf count, body]) ∧
      SchemaKernelJoin.run kind count body = some output := by
  constructor
  · intro h
    obtain_dep ⟨input, hPacket, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨⟨count, body⟩, hEnvelope, hOutput⟩ := Option.bind_eq_some_iff.mp hRest
    rw [(SchemaEnvelope.decode_eq_some_iff tag count input body).mp hEnvelope] at hPacket
    exact ⟨count, body, hPacket, hOutput⟩
  · rintro ⟨count, body, hPacket, hOutput⟩
    simp [runBranch, hPacket, SchemaEnvelope.decode, leaf, hOutput]

/-- 两个模式标签互斥；替换不被加入现有的 ZFC 公理表。 -/
noncomputable def run (packet : Nat) : Option Tree :=
  (runBranch 8 .separation packet).orElse (fun _ => runBranch 9 .collection packet)

theorem run_of_branch (entry : Nat × SchemaTemplate.Kind) (hEntry : entry ∈ entries)
    (packet : Nat) (output : Tree) (h : runBranch entry.1 entry.2 packet = some output) :
    run packet = some output := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hEntry
  rcases hEntry with rfl | rfl
  · simp [run, h]
  · cases hFirst : runBranch 8 .separation packet with
    | none => simp [run, hFirst, h]
    | some first =>
      obtain_dep ⟨n, body, hPacket, _⟩ := (branch_spec 8 .separation packet first).mp hFirst
      obtain_dep ⟨m, other, hOther, _⟩ := (branch_spec 9 .collection packet output).mp h
      rw [hPacket] at hOther
      cases hOther

theorem run_spec (packet : Nat) (output : Tree) : run packet = some output ↔
    ∃ entry, entry ∈ entries ∧ runBranch entry.1 entry.2 packet = some output := by
  constructor
  · intro h
    cases hFirst : runBranch 8 .separation packet with
    | none => exact ⟨(9, .collection), by simp [entries] , by simpa [run, hFirst] using h⟩
    | some first =>
      have hEq : first = output := by simpa [run, hFirst] using h
      subst first
      exact ⟨(8, .separation), by simp [entries] , hFirst⟩
  · rintro ⟨entry, hEntry, hBranch⟩
    exact run_of_branch entry hEntry packet output hBranch

/-- 原树、参数数目和正文是仅有的三个外层见证。 -/
noncomputable def witnesses (tag count : Nat) (body : Tree) : Fin 3 → Nat := fun i =>
  [treeValue (.node tag [leaf count, body]), count, treeValue body][i]

theorem witnesses_bound (tag count : Nat) (body : Tree) (i : Fin 3) :
    witnesses tag count body i < tableBoundValue (NatPacket.encode (.node tag [leaf count, body])) + 1 := by
  have hRaw := ObjectRawTreeBounds.packet_bound (.node tag [leaf count, body])
  have hCount := SchemaEnvelope.count_le tag count body
  have hBody := SchemaEnvelope.body_le tag count body
  have hAll := ObjectPacket.list_bounds
    [treeValue (.node tag [leaf count, body]), count, treeValue body]
    (tableBoundValue (NatPacket.encode (.node tag [leaf count, body]))) (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
  exact Nat.lt_succ_of_le (hAll i)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
end _merged_1_SchemaPacketData

section _merged_2_SchemaPacketGraph
/-! # 模式传输包到内核 quotation 的固定二元对象公式 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectArithmeticTerm
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def checks {bound free : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (env : Fin 3 → SetTerm bound free) (packet output : SetTerm bound free) : List (SetFormula bound free) :=
  [ObjectPacket.condition packet (env 0), SchemaEnvelope.link tag (env 0) (env 1) (env 2),
    SchemaKernelJoin.condition kind (env 1) (env 2) output]

noncomputable def matrix {bound free : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (env : Fin 3 → SetTerm bound free) (packet output : SetTerm bound free) : SetFormula bound free :=
  allOf (checks tag kind env packet output)

theorem matrix_delta0 {bound free : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (env : Fin 3 → SetTerm bound free) (packet output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (matrix tag kind env packet output) := by
  apply allOf_delta0
  intro φ hφ
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact ObjectPacket.condition_delta0 _ _
  · exact .equal _ _
  · exact SchemaKernelJoin.condition_delta0 _ _ _ _

@[simp] theorem matrix_substituteMapped {sb sf tb tf : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (env : Fin 3 → SetTerm sb sf) (packet output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (matrix tag kind env packet output).substituteMapped bs fs =
      matrix tag kind (fun i => (env i).substituteMapped bs fs)
        (packet.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [matrix, checks, ObjectPacket.condition]

noncomputable def boundedTemplate (tag : Nat) (kind : SchemaTemplate.Kind) : FormulaTemplate.Ternary where
  body := quantify 3 (.fvar .here)
    (matrix tag kind (fun i => .bvar (project_bound_variable i))
      (.fvar (.there .here)) (.fvar (.there (.there .here))))

noncomputable def bounded {bound free : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (limit packet output : SetTerm bound free) : SetFormula bound free :=
  boundedTemplate tag kind limit packet output

@[simp] theorem bounded_substituteMapped {sb sf tb tf : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (limit packet output : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (bounded tag kind limit packet output).substituteMapped bs fs = bounded tag kind
      (limit.substituteMapped bs fs) (packet.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp only [bounded, FormulaTemplate.apply_three, FormulaTemplate.instantiate_substituteMapped]
  congr 1
  funext sort v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v

noncomputable def limitTerm {bound free : SetContext} (packet : SetTerm bound free) : SetTerm bound free := Sₘ(tableBound packet)

noncomputable def branch {bound free : SetContext} (tag : Nat) (kind : SchemaTemplate.Kind)
    (packet output : SetTerm bound free) : SetFormula bound free :=
  bounded tag kind (limitTerm packet) packet output

noncomputable def condition {bound free : SetContext} (packet output : SetTerm bound free) : SetFormula bound free :=
  anyOf (entries.map (fun entry => branch entry.1 entry.2 packet output))

@[simp] theorem condition_substituteMapped {sb sf tb tf : SetContext} (packet output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition packet output).substituteMapped bs fs =
      condition (packet.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition, branch, limitTerm, tableBound, Function.comp_def,
    Term.substituteMapped, Arguments.substituteMapped]

noncomputable def template : FormulaTemplate.Binary where
  body := condition (.fvar .here) (.fvar (.there .here))

@[simp] theorem template_apply {bound free : SetContext} (packet output : SetTerm bound free) :
    template packet output = condition packet output := by
  simp [template, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theorem condition_delta0 {bound free : SetContext} (packet output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition packet output) := by
  apply anyOf_delta0
  intro φ hφ
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hφ
  exact FormulaTemplate.instantiate_delta0 _ (quantify_delta0 _ _ _ (matrix_delta0 _ _ _ _ _)) _

theorem template_delta0 : Formula.IsDelta0 set_levy_bound template.body := condition_delta0 _ _

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
end _merged_2_SchemaPacketGraph
