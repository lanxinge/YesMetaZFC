import YesMetaZFC.SetTheory.FlatPairing.Rank
import YesMetaZFC.SetTheory.Descriptive.Demand.MapIteration
import YesMetaZFC.Model.SetTheory.Internal.Theory

section _merged_0_Sequence
/-! # 全部内部有限元组的平坦编码

将赋值的前 n 项反复配对。递归指标是模型自己的 ω；轨道图只需是 Vν 的
子集，每个有限前缀的编码则已经属于 Vν。这里不把内部自然数换成外部 Nat。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fs_trace_d / fs_trace_m (ω X f H) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(H, ω, X) ∧ (∀ z, Formula.satisfies_isEmpty_iff(z) →
    Formula.satisfies_orderedPairMem_iff(z, z, H)) ∧ ∀ x i j p q, Formula.satisfies_isSuccessor_iff(i, x) → Formula.satisfies_orderedPairMem_iff(x, j, H) →
    Formula.satisfies_orderedPairMem_iff(i, p, H) → Formula.satisfies_orderedPairMem_iff(x, q, f) → OrderedPairConvention.Interpretation.satisfies_code_iff(p, j, q)⟫

private set_predicate fs_next_native_d / fs_next_m (f a b) in M using I satisfies fs_next_native_sat_l :=
  ⟪∃ x3 x4 x5 x6 x7, OrderedPairConvention.Interpretation.satisfies_code_iff(a, x3, x4) ∧
    Formula.satisfies_isSuccessor_iff(x5, x3) ∧ Formula.satisfies_orderedPairMem_iff(x3, x7, f) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(x6, x4, x7) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(b, x5, x6)⟫

private theorem fs_next_sat_l {d} (ρ : Env M d) (f a b : Term d) :
    Formula.satisfies ρ (fs_next_m (𝒞 := 𝒞) f a b) ↔ ∃ i p j q x,
      I.Codes (a.eval ρ) i p ∧ M.SuccessorOf j i ∧ M.PairMember I i x (f.eval ρ) ∧
        I.Codes q p x ∧ I.Codes (b.eval ρ) j q := by
  simp only [fs_next_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    I.satisfies_code_iff, Formula.satisfies_isSuccessor_iff, Formula.satisfies_orderedPairMem_iff I,
    Definitional.Term.eval_weaken]; rfl

/-- 对配对闭合的集合，实际构造所有内部有限前缀的编码轨道。 -/
theorem fs_trace_exists_l (hZF : M.Models ZF) {ω X f : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hz : ∀ z, (∀ x, ¬ M.mem x z) → M.mem z X)
    (closed : ∀ p x q, M.mem p X → M.mem x X → I.Codes q p x → M.mem q X) :
    ∃ H, Fs_trace_d I ω X f H := by
  obtain_dep ⟨S, hS⟩ := ZF.exists_cartesianProduct hZF I ω X
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  let φ : BinarySchema 1 := { code := closedₛ fs_next_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest }
  have read a b : φ.denote ρ a b ↔ ∃ i p j q x,
      I.Codes a i p ∧ M.SuccessorOf j i ∧ M.PairMember I i x f ∧ I.Codes q p x ∧ I.Codes b j q :=
    readₛ fs_next_sat_l I ((ρ.push a).push b) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, hF, val⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := S) (target := S) (by
    intro a ha
    obtain_dep ⟨i, hi, p, hp, code⟩ := (hS a).mp ha
    obtain_dep ⟨x, hx, hix⟩ := hf.2.2 i hi
    obtain_dep ⟨j, succ, _⟩ := hω.1.2 i hi
    obtain_dep ⟨q, cq⟩ := I.total p x
    obtain_dep ⟨b, cb⟩ := I.total j q
    exact ⟨b, (read a b).mpr ⟨i, p, j, q, x, code, succ, hix, cq, cb⟩⟩) (by
    intro a _ b c hb hc
    obtain_dep ⟨i, p, j, q, x, ca, sj, fx, cq, cb⟩ := (read a b).mp hb
    obtain_dep ⟨i', p', j', q', x', ca', sj', fx', cq', cc⟩ := (read a c).mp hc
    obtain_dep ⟨ei, ep⟩ := I.injective ca' ca
    subst i'; subst p'
    have ej := Structure.SuccessorOf.eq hZF.1 sj' sj
    have ex := hf.1.2 i x' x fx' fx
    subst j'; subst x'
    have eq := I.unique cq' cq
    subst q'
    exact I.unique cb cc) (by
    intro a b ha hb
    obtain_dep ⟨i, hi, p, hp, ca⟩ := (hS a).mp ha
    obtain_dep ⟨i', p', j, q, x, ca', sj, fx, cq, cb⟩ := (read a b).mp hb
    obtain_dep ⟨ei, ep⟩ := I.injective ca' ca
    subst i'; subst p'
    obtain_dep ⟨j', sj', hj'⟩ := hω.1.2 i hi
    exact (hS b).mpr ⟨j, Structure.SuccessorOf.eq hZF.1 sj' sj ▸ hj', q,
      closed p x q hp (hf.output_mem_of_pairMember fx) cq, cb⟩)
  obtain_dep ⟨z, ez, hzω⟩ := hω.1.1
  obtain_dep ⟨a, ca⟩ := I.total z z
  obtain_dep ⟨G, hG, zero, step⟩ := ZFC.iterate_l I hZF hω hF ((hS a).mpr ⟨z, hzω, z, hz z ez, ca⟩)
  have next {i j s t} (succ : M.SuccessorOf j i) (hs : M.PairMember I i s G) (ht : M.PairMember I j t G) :=
    (read s t).mp ((val s t).mp (step i j s t succ hs ht)).2
  let η : Env M 1 := ⟨fun _ => G, fun _ => G⟩
  let ψ : UnarySchema 1 := { code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (.existsE (𝒞.code (.bound 1) (.bound 2) .newest))) }
  have index k : ψ.denote η k ↔ ∀ s, M.PairMember I k s G → ∃ p, I.Codes s k p := by
    simp only [ψ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_exists_iff, I.satisfies_code_iff]; rfl
  have aligned : ∀ k, M.mem k ω → ∀ s, M.PairMember I k s G → ∃ p, I.Codes s k p := by
    apply hω.induction
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ η ω
      exact ⟨C, fun k => (hC k).trans (and_congr_right fun _ => index k)⟩
    · intro e he s hs
      have eq := hZF.1.eq_of_same_members z e (fun x => iff_of_false (ez x) (he x))
      have es := hG.1.2 e s a hs (zero e he)
      exact ⟨z, eq ▸ es.symm ▸ ca⟩
    · intro i hi ih j succ t ht
      obtain_dep ⟨s, _, hs⟩ := hG.2.2 i hi
      obtain_dep ⟨p, cs⟩ := ih s hs
      obtain_dep ⟨i', p', j', q, x, cs', sj, _, _, ct⟩ := next succ hs ht
      obtain_dep ⟨ei, ep⟩ := I.injective cs' cs
      subst i'; subst p'
      exact ⟨q, Structure.SuccessorOf.eq hZF.1 sj succ ▸ ct⟩
  let χ : BinarySchema 1 := { code := closedₛ .existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3)) (𝒞.code .newest (.bound 2) (.bound 1))) }
  have project k p : χ.denote η k p ↔ ∃ s, M.PairMember I k s G ∧ I.Codes s k p := by
    simp only [χ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff]; rfl
  obtain_dep ⟨H, hH, ph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I χ η (source := ω) (target := X) (by
    intro k hk
    obtain_dep ⟨s, _, hs⟩ := hG.2.2 k hk
    obtain_dep ⟨p, cp⟩ := aligned k hk s hs
    exact ⟨p, (project k p).mpr ⟨s, hs, cp⟩⟩) (by
    intro k _ p q hp hq
    obtain_dep ⟨s, hs, cs⟩ := (project k p).mp hp
    obtain_dep ⟨t, ht, ct⟩ := (project k q).mp hq
    have eq := hG.1.2 k t s ht hs
    exact (I.injective cs (eq ▸ ct)).2) (by
    intro k p _ hp
    obtain_dep ⟨s, hs, cs⟩ := (project k p).mp hp
    obtain_dep ⟨i, _, q, hq, cq⟩ := (hS s).mp (hG.output_mem_of_pairMember hs)
    exact (I.injective cq cs).2 ▸ hq)
  refine ⟨H, hH, ?_, ?_⟩
  · intro e he
    have eq := hZF.1.eq_of_same_members z e (fun x => iff_of_false (ez x) (he x))
    exact (ph e e).mpr ⟨eq ▸ hzω, (project e e).mpr ⟨a, zero e he, eq ▸ ca⟩⟩
  · intro i j p q x succ hp hq hx
    obtain_dep ⟨s, hs, cs⟩ := (project i p).mp ((ph i p).mp hp).2
    obtain_dep ⟨t, ht, ct⟩ := (project j q).mp ((ph j q).mp hq).2
    obtain_dep ⟨i', p', j', q', x', cs', _, hx', cq, ct'⟩ := next succ hs ht
    obtain_dep ⟨ei, ep⟩ := I.injective cs' cs
    subst i'; subst p'
    obtain_dep ⟨ej, eq⟩ := I.injective ct' ct
    subst j'; subst q'
    exact hf.1.2 i x' x hx' hx ▸ cq

end YesMetaZFC.SetTheory
end _merged_0_Sequence

section _merged_1_Finite
/-! # 平坦前缀的精确反解

同长度前缀编码相等，当且仅当两份赋值在该长度内逐点相等。
证明一次内部归纳同时给出唯一性与单射性，供满足关系的量词步直接使用。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem Fs_trace_d.prefix_l (hZF : M.Models ZF) {ω X f g H G n p q : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hg : M.IsSetFunctionFromTo I g ω X)
    (h : Fs_trace_d I ω X f H) (k : Fs_trace_d I ω X g G) (hn : M.mem n ω)
    (hp : M.PairMember I n p H) (hq : M.PairMember I n q G) :
    p = q ↔ Senv_agree_d I n f g := by
  let ρ : Env M 4 := ⟨Fin.cases G (Fin.cases H (Fin.cases g (fun _ => f))), fun _ => f⟩
  let φ : UnarySchema 4 := { code := closedₛ .forallE (.forallE
    (.imp (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 1) (.bound 4))
      (.imp (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3))
        (.iff (Formula.extensionalEq (.bound 1) .newest)
          (senv_agree_m (𝒞 := 𝒞) (.bound 2) (.bound 6) (.bound 5)))))) }
  have sat i : φ.denote ρ i ↔ ∀ p q, M.PairMember I i p H → M.PairMember I i q G →
      (p = q ↔ Senv_agree_d I i f g) := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, senv_agree_sat_l I]; rfl
  have all : ∀ i, M.mem i ω → ∀ p q, M.PairMember I i p H → M.PairMember I i q G →
      (p = q ↔ Senv_agree_d I i f g) := by
    apply hω.induction
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨C, fun i => (hC i).trans (and_congr_right fun _ => sat i)⟩
    · intro z hz p q hp hq
      exact ⟨fun _ i _ hi => (hz i hi).elim, fun _ =>
        (h.1.1.2 z p z hp (h.2.1 z hz)).trans (k.1.1.2 z z q (k.2.1 z hz) hq)⟩
    · intro i hi ih j succ p q hp hq
      obtain_dep ⟨a, _, ha⟩ := h.1.2.2 i hi
      obtain_dep ⟨b, _, hb⟩ := k.1.2.2 i hi
      obtain_dep ⟨x, _, hx⟩ := hf.2.2 i hi
      obtain_dep ⟨y, _, hy⟩ := hg.2.2 i hi
      have cp := h.2.2 i j a p x succ ha hp hx
      have cq := k.2.2 i j b q y succ hb hq hy
      constructor
      · intro eq
        obtain_dep ⟨ab, xy⟩ := I.injective cp (eq.symm ▸ cq)
        have old := (ih a b ha hb).mp ab
        intro t z ht
        rcases (succ t).mp ht with ht | ht
        · exact old t z ht
        · have ti := hZF.1.eq_of_same_members t i ht
          subst t
          exact ⟨fun hz => hf.1.2 i z x hz hx ▸ xy.symm ▸ hy,
            fun hz => hg.1.2 i z y hz hy ▸ xy ▸ hx⟩
      · intro agree
        have ab := (ih a b ha hb).mpr (fun t z ht => agree t z ((succ t).mpr (Or.inl ht)))
        have xy := hg.1.2 i x y ((agree i x succ.predecessor_mem).mp hx) hy
        exact I.unique cp (ab.symm ▸ xy.symm ▸ cq)
  exact all n hn p q hp hq

set_predicate Fs_code_d / fs_code_m (ω X f n p) in M using I :=
  ⟪∃ H, Fs_trace_d(ω, X, f, H) ∧ Formula.satisfies_orderedPairMem_iff(n, p, H)⟫

/-- 扩大对象域保持同一条编码轨道，编码本身不改变。 -/
theorem Fs_code_d.mono_l {ω A B f n p : M.Domain} (h : Fs_code_d I ω A f n p)
    (sub : M.MemberSubset A B) : Fs_code_d I ω B f n p := by
  obtain_dep ⟨H, trace, hp⟩ := h
  exact ⟨H, ⟨⟨trace.1.1, trace.1.2.1, fun i hi =>
    (trace.1.2.2 i hi).imp fun x hx => ⟨sub x hx.1, hx.2⟩⟩, trace.2⟩, hp⟩

theorem Fs_code_d.prefix_l (hZF : M.Models ZF) {ω X f g n p q : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hg : M.IsSetFunctionFromTo I g ω X)
    (h : Fs_code_d I ω X f n p) (k : Fs_code_d I ω X g n q) : p = q ↔ Senv_agree_d I n f g := by
  obtain_dep ⟨H, hH, hp⟩ := h
  obtain_dep ⟨G, hG, hq⟩ := k
  exact hH.prefix_l I hZF hω hf hg hG (hH.1.input_mem_of_pairMember hp) hp hq

theorem Fs_code_d.bound_l {ω X f n p : M.Domain} (h : Fs_code_d I ω X f n p) : M.mem n ω ∧ M.mem p X :=
  h.elim fun _ h => ⟨h.1.1.input_mem_of_pairMember h.2, h.1.1.output_mem_of_pairMember h.2⟩

theorem Fs_code_d.transport_l (hZF : M.Models ZF) {ω X f g G n p : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hg : M.IsSetFunctionFromTo I g ω X)
    (trace : Fs_trace_d I ω X g G) (h : Fs_code_d I ω X f n p) (agree : Senv_agree_d I n f g) :
    Fs_code_d I ω X g n p := by
  obtain_dep ⟨q, _, hq⟩ := trace.1.2.2 n (h.bound_l I).1
  have code : Fs_code_d I ω X g n q := ⟨G, trace, hq⟩
  exact ((h.prefix_l I hZF hω hf hg code).mpr agree).symm ▸ code

end YesMetaZFC.SetTheory
end _merged_1_Finite
