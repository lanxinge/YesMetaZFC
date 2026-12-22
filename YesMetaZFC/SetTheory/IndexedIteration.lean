import YesMetaZFC.SetTheory.DependentChoice

/-! # 原 ZF 中实际函数图的带指标 ω 递归

状态为 (指标,当前值)，下一状态由后继指标与给定函数图唯一决定。
原公式的内部 ω 归纳核验第一坐标，再投影出所需序列；不使用对象选择公理。
-/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ indexed_iteration_l (hZF : M.Models ZF) {ω X D F a} (hω : M.IsOmega ω)
    (hD : M.IsCartesianProduct I D ω X) (hF : M.IsSetFunctionFromTo I F D X) (ha : M.mem a X) :
    ∃ Q, M.IsSetFunctionFromTo I Q ω X ∧
      (∀ o, (∀ x, ¬ M.mem x o) → M.PairMember I o a Q) ∧
      ∀ i j x y, M.SuccessorOf j i → M.PairMember I i x Q → M.PairMember I j y Q →
        ∃ p, I.Codes p i x ∧ M.PairMember I p y F := by
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let ψ : BinarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (𝒞.code (.bound 5) (.bound 3) (.bound 2))
        (.conj (𝒞.code (.bound 4) (.bound 1) .newest)
          (.conj (Formula.isSuccessor (.bound 1) (.bound 3))
            (Formula.orderedPairMem 𝒞 (.bound 5) .newest (.bound 6)))))))) }
  have hψ s t : ψ.denote ρ s t ↔ ∃ i x j y,
      I.Codes s i x ∧ I.Codes t j y ∧ M.SuccessorOf j i ∧ M.PairMember I s y F := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      I.realizes, Formula.satisfies_isSuccessor_iff, Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain_dep ⟨R, hR, hr⟩ := exists_setFunctionFromTo_of_denote hZF I ψ ρ (source := D) (target := D) (by
    intro s hsD
    obtain_dep ⟨i, hi, x, _, hs⟩ := (hD s).mp hsD
    chaseₛ [hF] at s as ⟨y, _, hsy⟩
    obtain_dep ⟨j, hj, _⟩ := hω.1.2 i hi
    obtainₛ t from I.total j y
    balance via []) (by
    intro s _ t u ht hu
    obtain_dep ⟨i, x, j, y, hs, ht, hj, hy⟩ := (hψ s t).mp ht
    obtain_dep ⟨i', x', j', y', hs', hu, hj', hy'⟩ := (hψ s u).mp hu
    obtain ⟨rfl, rfl⟩ := I.injective hs hs'
    have hej := Structure.SuccessorOf.eq hZF.1 hj hj'
    have hey := hF.1.2 s y y' hy hy'
    subst j' y'
    balance [I.unique]) (by
    intro s t hsD ht
    obtain_dep ⟨i, x, j, y, hs, ht, hj, hy⟩ := (hψ s t).mp ht
    obtain_dep ⟨i', hi, x', _, hs'⟩ := (hD s).mp hsD
    obtain ⟨rfl, rfl⟩ := I.injective hs hs'
    obtain_dep ⟨j', hj', hjω⟩ := hω.1.2 i hi
    have hej := Structure.SuccessorOf.eq hZF.1 hj' hj
    exact (hD t).mpr ⟨j, hej ▸ hjω, y, by chaseₛ, ht⟩)
  obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
  obtainₛ s from I.total o a
  obtain_dep ⟨G, hG, hz, hg⟩ := ZFC.iterate_l I hZF hω hR ((hD s).mpr ⟨o, hoω, a, ha, hs⟩)
  have coords : ∀ i, M.mem i ω → ∀ s, M.PairMember I i s G → ∃ x, I.Codes s i x := by
    apply hω.induction (fun i => ∀ s, M.PairMember I i s G → ∃ x, I.Codes s i x)
    · let δ : Env M 1 := ⟨fun _ => G, fun _ => G⟩
      let θ : UnarySchema 1 := {
        code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
          (.existsE (𝒞.code (.bound 1) (.bound 2) .newest))) }
      obtainₛ C from separation_exists_d hZF θ δ ω
      exact ⟨C, fun i => by simpa only [schema_read, θ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I, I.realizes] using! hC i⟩
    · intro e he t het
      have heo := hZF.1.eq_of_same_members e o (fun x => iff_of_false (he x) (ho x))
      chaseₛ
    · intro i hi ih j hij t hjt
      chaseₛ [hG] at i as ⟨r, _, hir⟩
      obtain ⟨x, hri⟩ := ih r hir
      obtain_dep ⟨i', x', j', y, hr', ht', hji, _⟩ := (hψ r t).mp ((hr r t).mp (fillₛ hg via [])).2
      obtain ⟨hei, _⟩ := I.injective hri hr'
      subst i'
      have hej := Structure.SuccessorOf.eq hZF.1 hji hij
      balance via []
  let δ : Env M 1 := ⟨fun _ => G, fun _ => G⟩
  let θ : BinarySchema 1 := { code := closedₛ .existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3))
    (𝒞.code .newest (.bound 2) (.bound 1))) }
  have hθ i x : θ.denote δ i x ↔ ∃ s, M.PairMember I i s G ∧ I.Codes s i x := by
    simp only [schema_eval, θ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, I.realizes]
    rfl
  obtain_dep ⟨Q, hQ, hq⟩ := exists_setFunctionFromTo_of_denote hZF I θ δ (source := ω) (target := X) (by
    chaseₛ) (by
    intro i _ x y hx hy
    obtain_dep ⟨s, his, hs⟩ := (hθ i x).mp hx
    obtain_dep ⟨t, hit, ht⟩ := (hθ i y).mp hy
    have he := hG.1.2 i s t his hit
    balance [I.injective]) (by
    intro i x _ hx
    obtain_dep ⟨s, his, hs⟩ := (hθ i x).mp hx
    obtain_dep ⟨j, _, y, hy, hs'⟩ := (hD s).mp (by chaseₛ)
    balance [I.injective])
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro e he
    have heo := hZF.1.eq_of_same_members e o (fun x => iff_of_false (he x) (ho x))
    balance [hq]
  · intro i j x y hij hix hjy
    obtain_dep ⟨s, his, hs⟩ := (hθ i x).mp ((hq i x).mp hix).2
    obtain_dep ⟨t, hjt, ht⟩ := (hθ j y).mp ((hq j y).mp hjy).2
    obtain_dep ⟨i', x', j', y', hs', ht', _, hsy⟩ := (hψ s t).mp ((hr s t).mp (fillₛ hg via [])).2
    obtain ⟨_, hey⟩ := I.injective ht' ht
    balance via []

end YesMetaZFC.SetTheory.ZF
