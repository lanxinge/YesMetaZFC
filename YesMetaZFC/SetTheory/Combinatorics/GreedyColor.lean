import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 内部自然数图的贪心染色 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Gc_neighbor_d / gc_neighbor_m (G n i) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(i, n, G)⟫

private set_predicate Gc_free_d / gc_free_m (G n s c) in M using I :=
  ⟪∀ i ∈ n, Gc_neighbor_d(G, n, i) → ¬ Formula.satisfies_orderedPairMem_iff(i, c, s)⟫

private set_predicate Gc_pick_d / gc_pick_m (G k s c) in M using I :=
  ⟪c ∈ k ∧ ∃ n, Formula.satisfies_isDomain_iff(n, s) ∧
    Gc_free_d(G, n, s, c) ∧ ∀ d ∈ c, ¬ Gc_free_d(G, n, s, d)⟫

/-- 每个顶点有至多 m 个在前邻点时，沿内部 ω 递归取最小可用颜色。 -/
theorem gc_greedy_l (Z : M.Models ZF) {ω m k G} (hω : M.IsOmega ω)
    (hm : M.mem m ω) (hk : M.SuccessorOf k m)
    (degree : ∀ n, M.mem n ω → ∃ A, M.CardinalLessOrEqual I A m ∧
      ∀ i, M.mem i A ↔ M.mem i n ∧ M.PairMember I i n G) :
    ∃ f, M.IsSetFunctionFromTo I f ω k ∧
      ∀ i j c, M.mem i j → M.PairMember I i j G → M.PairMember I i c f → ¬ M.PairMember I j c f := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  have ko := KP.successor_isOrdinal K (o.mem hm) hk
  obtain ⟨l, hl, hlω⟩ := hω.1.2 m hm
  have hkω := hl.eq Z.1 hk ▸ hlω
  let φ : BinarySchema 2 := {code := closedₛ (gc_pick_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => G, fun _ => G⟩ : Env M 1).push k
  have sat s c : φ.denote ρ s c ↔ Gc_pick_d I G k s c := readₛ gc_pick_sat_l I ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) ω k := by
    intro s ⟨_, n, hn, _, hs⟩
    obtain ⟨A, hA, h⟩ := degree n hn
    have free : ∃ c, M.mem c k ∧ Gc_free_d I G n s c := by
      apply Classical.byContradiction
      intro no
      obtain ⟨r, hr⟩ := ZF.exists_restriction Z I s A
      have rf := hr.isSetFunctionFromTo hs (fun i hi => ((h i).mp hi).1)
      have onto c (hc : M.mem c k) : ∃ i, M.mem i A ∧ M.PairMember I i c r := by
        apply Classical.byContradiction
        intro nh
        exact no ⟨c, hc, fun i hi hiG hic => nh
          ⟨i, (h i).mpr ⟨hi, hiG⟩, (hr.2 i c).mpr ⟨(h i).mpr ⟨hi, hiG⟩, hic⟩⟩⟩
      balance [ZF.finite_ordinal_not_le_l, ZF.ordinal_image_bound_l, o.mem, hk.predecessor_mem]
    let ψ : UnarySchema 3 := {code := closedₛ (gc_free_m (𝒞 := 𝒞)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := ((⟨fun _ => G, fun _ => G⟩ : Env M 1).push n).push s
    have read c : ψ.denote η c ↔ Gc_free_d I G n s c := readₛ gc_free_sat_l I ..
    obtain ⟨D, hD⟩ := ZF.separation_exists_d Z ψ η k
    have dd c : M.mem c D ↔ M.mem c k ∧ Gc_free_d I G n s c :=
      (hD c).trans (and_congr_right fun _ => read c)
    obtain ⟨c, hc, hmin⟩ := KP.mem_minimal_exists_d K (free.imp fun c h => (dd c).mpr h)
    obtain ⟨hck, hc⟩ := (dd c).mp hc
    have min d (hd : M.mem d c) (hf : Gc_free_d I G n s d) :=
      hmin d ((dd d).mpr ⟨ko.transitive c hck d hd, hf⟩) hd
    refine ⟨c, (sat s c).mpr ⟨hck, n, hs.2.1, hc, min⟩, fun d hd => ?_⟩
    obtain ⟨hdk, n', hdom, hf, hdmin⟩ := (sat s d).mp hd
    have e := hdom.eq Z.1 hs.2.1
    subst n'
    rcases ko.compare_eq_l Z.1 hdk hck with e | h | h
    · exact e
    · exact (min d h hf).elim
    · exact (hdmin c h hc).elim
  obtain ⟨f, hf, eval⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ o o (Or.inl rfl) op
    (fun s c _ h => ((sat s c).mp h).1)
  refine ⟨f, hf.2, fun i j c hij hG hic hjc => ?_⟩
  have hj := hf.2.input_mem_of_pairMember hjc
  obtain ⟨p, hp, h⟩ := eval j hj c hjc
  obtain ⟨_, n, hdom, hfree, _⟩ := (sat p c).mp h
  have nj := hdom.eq Z.1 (hp.isSetFunctionFromTo hf.2 (o.transitive j hj)).2.1
  exact hfree i (nj.symm ▸ hij) (nj.symm ▸ hG) ((hp.2 i c).mpr ⟨hij, hic⟩)

end YesMetaZFC.SetTheory.Combinatorics

