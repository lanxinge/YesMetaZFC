import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部唯一值的弱 Skolem 图

在实际内部公式及有限参数池上，唯一满足公式时取该值；无见证或见证不唯一时
精确返回指定点。整个运算是一张 ZF 中构造的集合函数图，不选择任意存在见证，
也不把命题中的存在性转成 Lean 的取值函数。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 当前载体中的唯一公式见证。 -/
set_predicate Wsk_unique_d / wsk_unique_m (ω c X u a i s x) in M using I :=
  ⟪x ∈ X ∧ ssk_wit_sat_l(ω, c, X, u, a, i, s, x) ∧ (∀ y ∈ X, ssk_wit_sat_l(ω, c, X, u, a, i, s, y) →
    Formula.satisfies_extensionalEq_iff_eq(y, x))⟫


/-- 非唯一的全部情形都返回同一个指定点。 -/
set_predicate Wsk_value_d / wsk_value_m (ω c X u a i s x) in M using I :=
  ⟪wsk_unique_sat_l(ω, c, X, u, a, i, s, x) ∨ ¬ (∃ y, wsk_unique_sat_l(ω, c, X, u, a, i, s, y)) ∧
    Formula.satisfies_extensionalEq_iff_eq(x, u)⟫


theorem wsk_value_total_l {ω c X u a i s : M.Domain} (hu : M.mem u X) :
    ∃ x, M.mem x X ∧ Wsk_value_d I ω c X u a i s x := by
  classical
  by_cases h : ∃ x, Wsk_unique_d I ω c X u a i s x
  · obtain_dep ⟨x, hx⟩ := h
    exact ⟨x, hx.1, Or.inl hx⟩
  · exact ⟨u, hu, Or.inr ⟨h, rfl⟩⟩

theorem wsk_value_unique_l {ω c X u a i s x y : M.Domain}
    (hx : Wsk_value_d I ω c X u a i s x)
    (hy : Wsk_value_d I ω c X u a i s y) : x = y := by
  rcases hx with hx | ⟨hx, rfl⟩
  · rcases hy with hy | ⟨hy, rfl⟩
    · exact (hx.2.2 y hy.1 hy.2.1).symm
    · exact False.elim (hy ⟨x, hx⟩)
  · rcases hy with hy | ⟨_, rfl⟩
    · exact False.elim (hx ⟨y, hy⟩)
    · rfl

set_predicate Wsk_choice_d / wsk_choice_m (ω c X u p x) in M using I :=
  ⟪∃ a i t s, OrderedPairConvention.Interpretation.satisfies_code_iff(t, a, i) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, t, s) ∧
    wsk_value_sat_l(ω, c, X, u, a, i, s, x)⟫


theorem wsk_choice_decode_l {ω c X u a i t s p x : M.Domain}
    (ht : I.Codes t a i) (hp : I.Codes p t s) :
    Wsk_choice_d I ω c X u p x ↔ Wsk_value_d I ω c X u a i s x := by
  constructor
  · rintro ⟨b, j, v, r, hv, hr, h⟩
    obtain ⟨rfl, rfl⟩ := I.injective hr hp
    obtain ⟨rfl, rfl⟩ := I.injective hv ht
    exact h
  · exact fun h => ⟨a, i, t, s, ht, hp, h⟩

theorem wsk_choice_unique_l {ω c X u p x y : M.Domain}
    (hx : Wsk_choice_d I ω c X u p x) (hy : Wsk_choice_d I ω c X u p y) : x = y := by
  obtain_dep ⟨a, i, t, s, ht, hp, hx⟩ := hx
  exact wsk_value_unique_l I hx ((wsk_choice_decode_l I ht hp).mp hy)

/-- 实际代码池、有限参数池及其完整唯一值函数图。 -/
structure Wsk_d (ω c X u C S T D K : M.Domain) : Prop where
  point : M.mem u X
  codes : Scode_d I ω C
  params : Fseq_space_d I ω X S
  labels : M.IsCartesianProduct I T C ω
  domain : M.IsCartesianProduct I D T S
  graph : M.IsSetFunctionFromTo I K D X
  spec : ∀ p x, M.PairMember I p x K ↔ M.mem p D ∧ Wsk_choice_d I ω c X u p x

/-- 唯一值收集只用 ZF；不调用原选择公理的任意见证统一化。 -/
theorem wsk_exists_l (hZF : M.Models ZF) {ω X u : M.Domain} (hω : M.IsOmega ω)
    (c : M.Domain) (hu : M.mem u X) : ∃ C S T D K, Wsk_d I ω c X u C S T D K := by
  obtain_dep ⟨C, hC⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω X
  obtain_dep ⟨T, hT⟩ := ZF.exists_cartesianProduct hZF I C ω
  obtain_dep ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I T S
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push c).push X).push u
  let φ : BinarySchema 4 := {
    code := closedₛ wsk_choice_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p x : φ.denote ρ p x ↔ Wsk_choice_d I ω c X u p x :=
    readₛ wsk_choice_sat_l I hZF.1 _ _ _ _ _ _ _
  obtain_dep ⟨K, hK, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := D) (target := X) (by
      intro p hp
      obtain_dep ⟨t, ht, s, _, hps⟩ := (hD p).mp hp
      obtain_dep ⟨a, _, i, _, hti⟩ := (hT t).mp ht
      obtain_dep ⟨x, _, hx⟩ := wsk_value_total_l I (ω := ω) (c := c) (a := a) (i := i) (s := s) hu
      exact ⟨x, (read p x).mpr ⟨a, i, t, s, hti, hps, hx⟩⟩)
    (fun p _ x y hx hy => wsk_choice_unique_l I ((read p x).mp hx) ((read p y).mp hy)) (by
      intro p x _ hx
      obtain_dep ⟨_, _, _, _, _, _, hx⟩ := (read p x).mp hx
      rcases hx with hx | ⟨_, rfl⟩
      · exact hx.1
      · exact hu)
  exact_pack ⟨C, S, T, D, K, hu, hC, hS, hT, hD, hK,
    fun p x => (spec p x).trans (and_congr_right fun _ => read p x)⟩

theorem Wsk_d.value_l {ω c X u C S T D K a i t s p x : M.Domain}
    (h : Wsk_d I ω c X u C S T D K) (ht : I.Codes t a i) (hp : I.Codes p t s) :
    M.PairMember I p x K ↔ M.mem p D ∧ Wsk_value_d I ω c X u a i s x :=
  (h.spec p x).trans (and_congr_right fun _ => wsk_choice_decode_l I ht hp)

theorem Wsk_d.on_unique_l {ω c X u C S T D K a i t s p x : M.Domain}
    (h : Wsk_d I ω c X u C S T D K) (ht : I.Codes t a i) (hp : I.Codes p t s)
    (hd : M.mem p D) (hx : Wsk_unique_d I ω c X u a i s x) : M.PairMember I p x K :=
  (h.value_l I ht hp).mpr ⟨hd, Or.inl hx⟩

theorem Wsk_d.on_nonunique_l {ω c X u C S T D K a i t s p : M.Domain}
    (h : Wsk_d I ω c X u C S T D K) (ht : I.Codes t a i) (hp : I.Codes p t s)
    (hd : M.mem p D) (hx : ¬ ∃ x, Wsk_unique_d I ω c X u a i s x) : M.PairMember I p u K :=
  (h.value_l I ht hp).mpr ⟨hd, Or.inr ⟨hx, rfl⟩⟩

theorem Wsk_d.graph_unique_l (hE : Extensional M) {ω c X u C S T D K L : M.Domain}
    (h : Wsk_d I ω c X u C S T D K) (g : Wsk_d I ω c X u C S T D L) : K = L := by
  apply hE.eq_of_same_members K L
  intro z
  constructor
  · intro hz
    obtain_dep ⟨p, x, code⟩ := h.graph.1.1 z hz
    exact (g.spec p x).mpr ((h.spec p x).mp ⟨z, code, hz⟩) |>.elim fun v hv =>
      (I.unique hv.1 code) ▸ hv.2
  · intro hz
    obtain_dep ⟨p, x, code⟩ := g.graph.1.1 z hz
    exact (h.spec p x).mpr ((g.spec p x).mp ⟨z, code, hz⟩) |>.elim fun v hv =>
      (I.unique hv.1 code) ▸ hv.2

/-- 两个真实模型自动共享同一公式码池和标签；不把同步的语言额外作为输入。 -/
theorem wsk_pair_exists_l (hZF : M.Models ZF) {ω X Y u v : M.Domain} (hω : M.IsOmega ω)
    (c d : M.Domain) (hu : M.mem u X) (hv : M.mem v Y) :
    ∃ C T A A' D D' K K', Wsk_d I ω c X u C A T D K ∧ Wsk_d I ω d Y v C A' T D' K' := by
  obtain_dep ⟨C, A, T, D, K, h⟩ := wsk_exists_l I hZF hω c hu
  obtain_dep ⟨C', A', T', D', K', g⟩ := wsk_exists_l I hZF hω d hv
  have codes : C' = C := hZF.1.eq_of_same_members C' C fun a => (g.codes a).trans (h.codes a).symm
  subst C'
  have labels : T' = T := hZF.1.eq_of_same_members T' T fun a => (g.labels a).trans (h.labels a).symm
  subst T'
  exact_pack ⟨C, T, A, A', D, D', K, K', h, g⟩

end YesMetaZFC.SetTheory.Internal
