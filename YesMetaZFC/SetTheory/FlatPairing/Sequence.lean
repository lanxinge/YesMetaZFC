import YesMetaZFC.SetTheory.FlatPairing.Rank
import YesMetaZFC.SetTheory.Descriptive.Demand.MapIteration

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
  obtain ⟨S, hS⟩ := ZF.exists_cartesianProduct hZF I ω X
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  let φ : BinarySchema 1 := { code := closedₛ fs_next_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest }
  have read a b : φ.denote ρ a b ↔ ∃ i p j q x,
      I.Codes a i p ∧ M.SuccessorOf j i ∧ M.PairMember I i x f ∧ I.Codes q p x ∧ I.Codes b j q :=
    readₛ fs_next_sat_l I ((ρ.push a).push b) (.bound 2) (.bound 1) .newest
  obtain ⟨F, hF, val⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := S) (target := S) (by
    intro a ha
    obtain ⟨i, hi, p, hp, code⟩ := (hS a).mp ha
    obtain ⟨x, hx, hix⟩ := hf.2.2 i hi
    obtain ⟨j, succ, _⟩ := hω.1.2 i hi
    obtain ⟨q, cq⟩ := I.total p x
    obtain ⟨b, cb⟩ := I.total j q
    exact ⟨b, (read a b).mpr ⟨i, p, j, q, x, code, succ, hix, cq, cb⟩⟩) (by
    intro a _ b c hb hc
    obtain ⟨i, p, j, q, x, ca, sj, fx, cq, cb⟩ := (read a b).mp hb
    obtain ⟨i', p', j', q', x', ca', sj', fx', cq', cc⟩ := (read a c).mp hc
    obtain ⟨ei, ep⟩ := I.injective ca' ca
    subst i'; subst p'
    have ej := Structure.SuccessorOf.eq hZF.1 sj' sj
    have ex := hf.1.2 i x' x fx' fx
    subst j'; subst x'
    have eq := I.unique cq' cq
    subst q'
    exact I.unique cb cc) (by
    intro a b ha hb
    obtain ⟨i, hi, p, hp, ca⟩ := (hS a).mp ha
    obtain ⟨i', p', j, q, x, ca', sj, fx, cq, cb⟩ := (read a b).mp hb
    obtain ⟨ei, ep⟩ := I.injective ca' ca
    subst i'; subst p'
    obtain ⟨j', sj', hj'⟩ := hω.1.2 i hi
    exact (hS b).mpr ⟨j, Structure.SuccessorOf.eq hZF.1 sj' sj ▸ hj', q,
      closed p x q hp (hf.output_mem_of_pairMember fx) cq, cb⟩)
  obtain ⟨z, ez, hzω⟩ := hω.1.1
  obtain ⟨a, ca⟩ := I.total z z
  obtain ⟨G, hG, zero, step⟩ := ZFC.iterate_l I hZF hω hF ((hS a).mpr ⟨z, hzω, z, hz z ez, ca⟩)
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
    · obtain ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ η ω
      exact ⟨C, fun k => (hC k).trans (and_congr_right fun _ => index k)⟩
    · intro e he s hs
      have eq := hZF.1.eq_of_same_members z e (fun x => iff_of_false (ez x) (he x))
      have es := hG.1.2 e s a hs (zero e he)
      exact ⟨z, eq ▸ es.symm ▸ ca⟩
    · intro i hi ih j succ t ht
      obtain ⟨s, _, hs⟩ := hG.2.2 i hi
      obtain ⟨p, cs⟩ := ih s hs
      obtain ⟨i', p', j', q, x, cs', sj, _, _, ct⟩ := next succ hs ht
      obtain ⟨ei, ep⟩ := I.injective cs' cs
      subst i'; subst p'
      exact ⟨q, Structure.SuccessorOf.eq hZF.1 sj succ ▸ ct⟩
  let χ : BinarySchema 1 := { code := closedₛ .existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3)) (𝒞.code .newest (.bound 2) (.bound 1))) }
  have project k p : χ.denote η k p ↔ ∃ s, M.PairMember I k s G ∧ I.Codes s k p := by
    simp only [χ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff]; rfl
  obtain ⟨H, hH, ph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I χ η (source := ω) (target := X) (by
    intro k hk
    obtain ⟨s, _, hs⟩ := hG.2.2 k hk
    obtain ⟨p, cp⟩ := aligned k hk s hs
    exact ⟨p, (project k p).mpr ⟨s, hs, cp⟩⟩) (by
    intro k _ p q hp hq
    obtain ⟨s, hs, cs⟩ := (project k p).mp hp
    obtain ⟨t, ht, ct⟩ := (project k q).mp hq
    have eq := hG.1.2 k t s ht hs
    exact (I.injective cs (eq ▸ ct)).2) (by
    intro k p _ hp
    obtain ⟨s, hs, cs⟩ := (project k p).mp hp
    obtain ⟨i, _, q, hq, cq⟩ := (hS s).mp (hG.output_mem_of_pairMember hs)
    exact (I.injective cq cs).2 ▸ hq)
  refine ⟨H, hH, ?_, ?_⟩
  · intro e he
    have eq := hZF.1.eq_of_same_members z e (fun x => iff_of_false (ez x) (he x))
    exact (ph e e).mpr ⟨eq ▸ hzω, (project e e).mpr ⟨a, zero e he, eq ▸ ca⟩⟩
  · intro i j p q x succ hp hq hx
    obtain ⟨s, hs, cs⟩ := (project i p).mp ((ph i p).mp hp).2
    obtain ⟨t, ht, ct⟩ := (project j q).mp ((ph j q).mp hq).2
    obtain ⟨i', p', j', q', x', cs', _, hx', cq, ct'⟩ := next succ hs ht
    obtain ⟨ei, ep⟩ := I.injective cs' cs
    subst i'; subst p'
    obtain ⟨ej, eq⟩ := I.injective ct' ct
    subst j'; subst q'
    exact hf.1.2 i x' x hx' hx ▸ cq

end YesMetaZFC.SetTheory
