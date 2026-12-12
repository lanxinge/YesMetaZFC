import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! # 内部有限域上的选值

从空图开始逐坐标接入关系的一条边。归纳命题由原公式表达，因此自然数界为
模型内部有限时仍能构造整张函数图。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fch_on_d / fch_on_m (R Y n) in M using I :=
  ⟪(∀ j ∈ n, ∃ y ∈ Y, Formula.satisfies_orderedPairMem_iff(j, y, R)) →
    ∃ G, Formula.satisfies_isFunctionFromTo_iff(G, n, Y) ∧ G ⊆ R⟫

/-- 从给定关系的内部有限行中同时取值，只用 ZF。 -/
theorem ZF.finite_choice_l (Z : M.Models ZF) {ω R Y n : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) (h : ∀ j, M.mem j n → ∃ y, M.mem y Y ∧ M.PairMember I j y R) :
    ∃ G, M.IsSetFunctionFromTo I G n Y ∧ M.MemberSubset G R := by
  let k := ZF.modelsKP Z
  let ρ : Env M 2 := ⟨Fin.cases Y (fun _ => R), fun _ => R⟩
  let φ : UnarySchema 2 := {code := closedₛ fch_on_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest}
  have sat j : φ.denote ρ j ↔ Fch_on_d I R Y j := readₛ fch_on_sat_l I Z.1 ..
  have all : ∀ j, M.mem j ω → Fch_on_d I R Y j := by
    apply hw.induction (Fch_on_d I R Y)
    · obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ ρ ω
      exact ⟨D, fun j => (hd j).trans (and_congr_right fun _ => sat j)⟩
    · intro z hz _
      have e := Structure.IsSequenceOfLength.empty I hz
      exact ⟨z, ⟨e.2.1, e.2.2, fun j hj => (hz j hj).elim⟩, fun p hp => (hz p hp).elim⟩
    · intro j jw ih l jl h
      obtain_dep ⟨F, fn, sub⟩ := ih (fun i hi => h i ((jl i).mpr (.inl hi)))
      obtain_dep ⟨y, hy, jy⟩ := h j jl.predecessor_mem
      obtain_dep ⟨G, gn, app⟩ := Combinatorics.tr_append_l I k (hw.members_areOrdinals k j jw) jl fn hy
      refine ⟨G, gn, fun p hp => ?_⟩
      obtain_dep ⟨i, x, tag⟩ := gn.1.1 p hp
      rcases (app i x).mp ⟨p, tag, hp⟩ with ⟨q, tag', hq⟩ | ⟨rfl, rfl⟩
      · exact I.unique tag' tag ▸ sub q hq
      · obtain ⟨q, tag', hq⟩ := jy
        exact I.unique tag' tag ▸ hq
  exact all n nw h

/-- 把有穷行上的可定义关系收集为实际选择图。 -/
theorem ZF.finite_uniformize_l (Z : M.Models ZF) {ω n Y : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) {m} (φ : BinarySchema m) (ρ : Env M m)
    (h : ∀ i, M.mem i n → ∃ y, M.mem y Y ∧ φ.denote ρ i y) :
    ∃ G, M.IsSetFunctionFromTo I G n Y ∧
      ∀ i y, M.PairMember I i y G → φ.denote ρ i y := by
  obtain_dep ⟨V, hv⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) n Y
  obtain_dep ⟨R, _, spec⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ V
  obtain_dep ⟨G, fn, sub⟩ := ZF.finite_choice_l I Z hw nw (R := R) (Y := Y) (by
    intro i hi
    obtain_dep ⟨y, hy, read⟩ := h i hi
    exact ⟨y, hy, (spec i y).mpr ⟨(hv i).mpr (.inl hi), (hv y).mpr (.inr hy), read⟩⟩)
  exact ⟨G, fn, fun i y ⟨p, tag, hp⟩ => ((spec i y).mp ⟨p, tag, sub p hp⟩).2.2⟩

end YesMetaZFC.SetTheory
