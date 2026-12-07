import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion

/-! # 实际可数初等链的并

内外两层调度共用：从内部函数图取真实值域和并，定向性给完整内部初等性，
ZFC 的内部可数并定理给可数性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Ch_keep_d / ch_keep_m (K X Y) in M :=
  ⟪Formula.satisfies_subset_iff(X,Y) ∧ (∀ a ∈ K, a ∈ X → ∀ x ∈ a, x ∈ Y ↔ x ∈ X)⟫

theorem Ch_keep_d.refl_l (K X : M.Domain) : Ch_keep_d K X X :=
  ⟨fun _ h => h,fun _ _ _ _ _ => Iff.rfl⟩

theorem Ch_keep_d.trans_l {K X Y W : M.Domain}
    (xy : Ch_keep_d K X Y) (yw : Ch_keep_d K Y W) : Ch_keep_d K X W :=
  ⟨fun x hx => yw.1 x (xy.1 x hx),fun a hK hX x hx =>
    (yw.2 a hK (xy.1 a hX) x hx).trans (xy.2 a hK hX x hx)⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem bh_chain_union_l (hZFC : M.Models ZFC) {ω H E P : M.Domain} (hω : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I E ω P)
    (rows : ∀ i X, M.PairMember I i X E → Bh_elem_d I ω H X ∧ M.CardinalLessOrEqual I X ω)
    (increasing : Cc_increasing_d I E) :
    ∃ A Y, (∀ X, M.mem X A ↔ ∃ i, M.PairMember I i X E) ∧ M.IsUnionOf Y A ∧
      Bh_elem_d I ω H Y ∧ M.CardinalLessOrEqual I Y ω := by
  have Z := ZFC.models_zf_l hZFC
  obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain ⟨Y,union⟩ := KP.exists_union (ZF.modelsKP Z) A
  have fnA : M.IsSetFunctionFromTo I E ω A := ⟨fn.1,fn.2.1,fun i hi =>
    (fn.2.2 i hi).imp fun X h => ⟨(range X).mpr ⟨i,h.2⟩,h.2⟩⟩
  have cc : Cc_union_d I E Y := fun x => (union x).trans (by
    constructor
    · rintro ⟨X,hX,hx⟩
      obtain ⟨i,edge⟩ := (range X).mp hX
      exact ⟨i,X,edge,hx⟩
    · rintro ⟨i,X,edge,hx⟩
      exact ⟨X,(range X).mpr ⟨i,edge⟩,hx⟩)
  have count := ZFC.cc_union_countable_l I hZFC hω fnA cc (by
    intro X hX
    obtain ⟨i,edge⟩ := (range X).mp hX
    exact (rows i X edge).2)
  obtain_dep ⟨o,_,ho⟩ := hω.1.1
  obtain_dep ⟨X₀,_,first⟩ := fn.2.2 o ho
  obtain_dep ⟨c,R,d,S,model,_,_⟩ := (rows o X₀ first).1
  have stages : ∀ X, M.mem X A → ∃ d S, Ssub_d I c d H R X S ∧ Selem_d I ω c d := by
    intro X hX
    obtain ⟨i,edge⟩ := (range X).mp hX
    obtain_dep ⟨c',R',d,S,model',sub,elem⟩ := (rows i X edge).1
    obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 model' model
    exact ⟨d,S,sub,elem⟩
  have directed : ∀ X W, M.mem X A → M.mem W A →
      ∃ T, M.mem T A ∧ M.MemberSubset X T ∧ M.MemberSubset W T := by
    intro X W hX hW
    obtain ⟨i,hi⟩ := (range X).mp hX
    obtain ⟨j,hj⟩ := (range W).mp hW
    rcases (hω.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare i (fn.input_mem_of_pairMember hi)
      j (fn.input_mem_of_pairMember hj) with eq | ij | ji
    · have eq := Z.1.eq_of_same_members i j eq
      subst j
      obtain rfl := fn.1.2 i X W hi hj
      exact ⟨X,hX,fun _ h => h,fun _ h => h⟩
    · exact ⟨W,hW,increasing i j X W ij hi hj,fun _ h => h⟩
    · exact ⟨X,hX,fun _ h => h,increasing j i W X ji hj hi⟩
  obtain_dep ⟨e,T,sub,elem⟩ := mh_elementary_union_l I Z hω model.1
    ⟨X₀,(range X₀).mpr ⟨o,first⟩⟩ union directed stages
  exact_pack ⟨A,Y,range,union,⟨c,R,e,T,model,sub,elem⟩,count⟩

end YesMetaZFC.SetTheory.Stationary
