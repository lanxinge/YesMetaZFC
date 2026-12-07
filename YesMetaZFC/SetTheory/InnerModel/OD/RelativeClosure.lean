import YesMetaZFC.SetTheory.InnerModel.OD.Parameters
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Relative
/-! # OD[A] 与 OD(A) 的统一内部参数域

false 只把整个 A 作为参数；true 另外允许 A 中的内部有限序列。后者的长度
属于模型自身的 ω，不把非标准参数列误当作宿主有限列表。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Oa_seq_d / oa_seq_m (A s) in M :=
  ⟪∃ ω n, Formula.satisfies_isOmega_iff(ω) ∧ n ∈ ω ∧ fn0_sat_l(n, A, s)⟫

theorem oa_seq_decode_l (hZF : M.Models ZF) {ω A s} (hω : M.IsOmega ω) : Oa_seq_d A s ↔
    ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s n A := by
  constructor
  · rintro ⟨v, n, hv, hn, hf⟩
    exact ⟨n, hv.2 ω hω.1 n hn, fn0_function_l (ZF.modelsKP hZF) hf⟩
  · exact fun ⟨n, hn, hf⟩ => ⟨ω, n, hω, hn, fn0_of_function_l (ZF.modelsKP hZF) hf⟩

variable (hE : Extensional M) (k : Bool) in
set_predicate Oa_param_d / oa_param_m (A p) in M using hE :=
  ⟪if k then (∃ s, Oa_seq_d(A, s) ∧ kpair_sat_l(p, A, s))
    else Formula.satisfies_extensionalEq_iff_eq(p, A)⟫

@[simp] theorem oa_param_closed_l {d} (k : Bool) (A p : Term d) (hA : A.freeSupport = []) (hp : p.freeSupport = []) :
    (oa_param_m k A p).FreeClosed := by cases k <;> simp -implicitDefEqProofs [oa_param_m, Definitional.Formula.FreeClosed, hA, hp]

variable (hE : Extensional M) (k : Bool) in
set_predicate Oa_d / oa_m (A x) in M using hE :=
  ⟪∃ p, Oa_param_d[k] (A, p) ∧ ob_sat_l(p, x)⟫

@[simp] theorem oa_closed_l {d} (k : Bool) (A x : Term d) (hA : A.freeSupport = []) (hx : x.freeSupport = []) :
    (oa_m k A x).FreeClosed := by simp -implicitDefEqProofs [oa_m, Definitional.Formula.FreeClosed, hA, hx]

theorem oa_bracket_l {A x : M.Domain} : Oa_d false A x ↔ Ob_d A x :=
  ⟨fun ⟨p, hp, h⟩ => (show p = A from hp) ▸ h, fun h => ⟨A, rfl, h⟩⟩

/-- 圆括号的陈述：整个 A 加一条内部有限 A 参数列。 -/
noncomputable abbrev Op_d (A x : M.Domain) := Oa_d true A x
theorem op_statement_l (hZF : M.Models ZF) {ω A x} (hω : M.IsOmega ω) : Op_d A x ↔
    ∃ n s p, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s n A ∧
      KPair_d M p A s ∧ Ob_d p x := by
  exact ⟨fun ⟨p, ⟨s, hs, hp⟩, hx⟩ => ((oa_seq_decode_l hZF hω).mp hs).elim fun n hn =>
      ⟨n, s, p, hn.1, hn.2, hp, hx⟩,
    fun ⟨n, s, p, hn, hs, hp, hx⟩ => ⟨p, ⟨s, (oa_seq_decode_l hZF hω).mpr ⟨n, hn, hs⟩, hp⟩, hx⟩⟩

theorem oa_seed_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) :
    ∃ p, Oa_param_d k A p ∧ Ob_d p A := by
  cases k with
  | false => exact ⟨A, rfl, ob_parameter_l hZF A⟩
  | true =>
    obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
    obtain_dep ⟨e, he, heω⟩ := hω.1.1
    obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP hZF)).total A e
    have hs : Oa_seq_d A e := ⟨ω, e, hω, heω,
      (fun z hz => (he z hz).elim), (fun z hz => (he z hz).elim), (fun z hz => (he z hz).elim)⟩
    exact ⟨p, ⟨e, hs, hp⟩, (ob_pair_components_l hZF p (ob_parameter_l hZF p) hp).1⟩

theorem oa_of_ob_l (hZF : M.Models ZF) (k : Bool) {A x : M.Domain} (h : Ob_d A x) : Oa_d k A x := by
  obtain_dep ⟨p, hp, ha⟩ := oa_seed_l hZF k A
  exact ⟨p, hp, ob_trans_l hZF ha h⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Relative

section _merged_1_RelativeClosure
/-! # 两种参数域的共同细化与有限定义闭性 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem oa_common_l (hZF : M.Models ZF) (k : Bool) {A p q : M.Domain}
    (hp : Oa_param_d k A p) (hq : Oa_param_d k A q) :
    ∃ r, Oa_param_d k A r ∧ Ob_d r p ∧ Ob_d r q := by
  cases k with
  | false =>
    change p = A at hp; change q = A at hq
    subst p q
    exact ⟨A, rfl, ob_parameter_l hZF A, ob_parameter_l hZF A⟩
  | true =>
    obtain_dep ⟨s, hs, hp⟩ := hp
    obtain_dep ⟨t, ht, hq⟩ := hq
    obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
    let I := kp_pair_l (ZF.modelsKP hZF)
    obtain_dep ⟨n, hn, hs⟩ := (oa_seq_decode_l hZF hω).mp hs
    obtain_dep ⟨m, hm, ht⟩ := (oa_seq_decode_l hZF hω).mp ht
    obtain_dep ⟨l, F, hl, _, hF, hS, hT⟩ := ZF.fseq_join_l I hZF hω hn hm hs ht
    obtain_dep ⟨r, hr⟩ := I.total A F
    obtain_dep ⟨ha, hf⟩ := ob_pair_components_l hZF r (ob_parameter_l hZF r) hr
    have hno := ob_ordinal_l hZF r (hω.members_areOrdinals (ZF.modelsKP hZF) n hn)
    have hmo := ob_ordinal_l hZF r (hω.members_areOrdinals (ZF.modelsKP hZF) m hm)
    have hso : Ob_d r s := by
      let φ : UnarySchema 2 := { code := closedₛ Formula.isRestriction kpair_convention_l .newest (.bound 1) (.bound 2) }
      let ρ : Env M 2 := ⟨Fin.cases F (fun _ => n), fun _ => F⟩
      exact ob_closed_l hZF r φ ρ (Fin.cases hf (fun _ => hno)) (fun g => by
        simp only [schema_read, φ]
        exact (Formula.satisfies_isRestriction_iff I (ρ.push g) .newest (.bound 1) (.bound 2)).trans
          ⟨fun hg => hg.eq hZF.1 hS, fun he => he.symm ▸ hS⟩)
    have hto : Ob_d r t := by
      let φ : UnarySchema 3 := { code := closedₛ fs_tail_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest }
      let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases n (fun _ => m)), fun _ => F⟩
      exact ob_closed_l hZF r φ ρ (Fin.cases hf (Fin.cases hno (fun _ => hmo))) (fun g => by
        simp only [schema_read, φ]
        exact (fs_tail_sat_l I hZF.1 (ρ.push g) (.bound 2) (.bound 3) (.bound 1) .newest).trans
          ⟨fun hg => fs_tail_unique_l I hZF.1 hg hT, fun he => he.symm ▸ hT⟩)
    exact ⟨r, ⟨F, (oa_seq_decode_l hZF hω).mpr ⟨l, hl, hF⟩, hr⟩,
      ob_pair_l hZF r ha hso hp, ob_pair_l hZF r ha hto hq⟩

theorem oa_finite_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n} (v : Fin n → M.Domain)
    (hv : ∀ i, Oa_d k A (v i)) : ∃ p, Oa_param_d k A p ∧ ∀ i, Ob_d p (v i) := by
  induction n with
  | zero =>
    obtain_dep ⟨p, hp, _⟩ := oa_seed_l hZF k A
    exact ⟨p, hp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨p, hp, h0⟩ := hv 0
    obtain_dep ⟨q, hq, h⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain_dep ⟨r, hr, hrp, hrq⟩ := oa_common_l hZF k hp hq
    exact ⟨r, hr, Fin.cases (ob_trans_l hZF hrp h0) (fun i => ob_trans_l hZF hrq (h i))⟩

theorem oa_unique_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n} (φ : UnarySchema n)
    (ρ : Env M n) (hρ : ∀ i, Oa_d k A (ρ.bound i)) {x} (hx : ∀ y, φ.denote ρ y ↔ y = x) : Oa_d k A x := by
  obtain_dep ⟨p, hp, h⟩ := oa_finite_l hZF k A ρ.bound hρ
  exact ⟨p, hp, ob_closed_l hZF p φ ρ h hx⟩

theorem oa_parameter_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) : Oa_d k A A :=
  oa_of_ob_l hZF k (ob_parameter_l hZF A)

theorem oa_ordinal_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {x} (hx : M.IsOrdinal x) : Oa_d k A x :=
  oa_of_ob_l hZF k (ob_ordinal_l hZF A hx)

/-- A 的每个成员都能作为圆括号参数：用实际单项序列保存它。 -/
theorem op_member_l (hZF : M.Models ZF) {A a : M.Domain} (ha : M.mem a A) : Op_d A a := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  obtain_dep ⟨n, hn, hnω⟩ := hω.1.2 e heω
  obtain_dep ⟨f, hf, hF⟩ := ZF.exists_constantFunction hZF I (source := n) ha
  obtain_dep ⟨p, hp⟩ := I.total A f
  have hfO := (ob_pair_components_l hZF p (ob_parameter_l hZF p) hp).2
  let φ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 1) }
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => e), fun _ => f⟩
  have hfa := (hF e a).mpr ⟨hn.predecessor_mem, rfl⟩
  have ho : Ob_d p a := ob_closed_l hZF p φ ρ
    (Fin.cases hfO (fun _ => ob_ordinal_l hZF p (Structure.IsOrdinal.of_no_members he)))
    (fun y => by
      simp only [schema_read, φ]
      exact (Formula.satisfies_orderedPairMem_iff I (ρ.push y) (.bound 2) .newest (.bound 1)).trans
        ⟨fun hy => hf.1.2 e y a hy hfa, fun hy => hy.symm ▸ hfa⟩)
  exact ⟨p, ⟨f, (oa_seq_decode_l hZF hω).mpr ⟨n, hnω, hf⟩, hp⟩, ho⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_RelativeClosure
