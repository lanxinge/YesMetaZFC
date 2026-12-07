import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 不可分辨元枚举的实际序数初段

给定真实递增枚举，先限制其函数图，再构造精确值域。所得域具有指定序型，
包括空初段和整个枚举；后续 Γ 的各初段保留同一个蓝图，不在短初段上重选真值。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Bp_initial_d (e α L : M.Domain) : Prop :=
  ∀ x, M.mem x L ↔ ∃ i, M.mem i α ∧ M.PairMember I i x e

/-- 任意序数初段的真实值域及其指定长度递增双射。 -/
theorem bp_initial_exists_l (hZF : M.Models ZF) {κ H e α : M.Domain}
    (hα : M.IsOrdinal α) (sub : M.MemberSubset α κ)
    (he : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ) :
    ∃ L f, Bp_initial_d I e α L ∧ M.MemberSubset L H ∧ M.IsRestrictionOf I f e α ∧
      M.IsSetBijectionFromTo I f α L ∧ M.IsIncreasingOrdinalSequence I f α := by
  obtain ⟨f, restrict⟩ := ZF.exists_restriction hZF I e α
  have ff := restrict.isSetFunctionFromTo he sub
  obtain ⟨L, range⟩ := ZF.exists_range_of_setFunction hZF I ff.1 ff.2.1
  have image : Bp_initial_d I e α L := fun x => (range x).trans
    ⟨fun ⟨i, hi⟩ => ⟨i, (restrict.2 i x).mp hi⟩,
      fun ⟨i, hi⟩ => ⟨i, (restrict.2 i x).mpr hi⟩⟩
  have fL : M.IsSetFunctionFromTo I f α L := ⟨ff.1, ff.2.1, fun i hi => by
    obtain_dep ⟨x, _, hx⟩ := ff.2.2 i hi
    exact ⟨x, (range x).mpr ⟨i, hx⟩, hx⟩⟩
  refine_pack ⟨L, f, image, ?_, restrict, ⟨⟨fL, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain_dep ⟨i, _, hix⟩ := (image x).mp hx
    exact he.output_mem_of_pairMember hix
  · intro i j x hi hj
    have hie := ((restrict.2 i x).mp hi).2
    have hje := ((restrict.2 j x).mp hj).2
    have hiκ := he.input_mem_of_pairMember hie
    have hjκ := he.input_mem_of_pairMember hje
    rcases inc.1.1.1.wellOrder.linear.compare i hiκ j hjκ with eq | lt | gt
    · exact hZF.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) x (inc.2 i hiκ j hjκ lt x x hie hje)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) x (inc.2 j hjκ i hiκ gt x x hje hie)).elim
  · intro x hx
    obtain ⟨i, hi⟩ := (range x).mp hx
    exact ⟨i, ff.input_mem_of_pairMember hi, hi⟩
  · refine ⟨⟨⟨hα, ff.1, ff.2.1⟩, ?_⟩, ?_⟩
    · intro i hi x hx
      exact inc.1.2 i (sub i hi) x ((restrict.2 i x).mp hx).2
    · intro i hi j hj hij x y hx hy
      exact inc.2 i (sub i hi) j (sub j hj) hij x y
        ((restrict.2 i x).mp hx).2 ((restrict.2 j y).mp hy).2

theorem Bp_initial_d.mono_l {e α β L N : M.Domain}
    (h : Bp_initial_d I e α L) (g : Bp_initial_d I e β N) (sub : M.MemberSubset α β) :
    M.MemberSubset L N := by
  intro x hx
  obtain_dep ⟨i, hi, hix⟩ := (h x).mp hx
  exact (g x).mpr ⟨i, sub i hi, hix⟩

theorem Bp_initial_d.unique_l (hE : Extensional M) {e α L N : M.Domain}
    (h : Bp_initial_d I e α L) (g : Bp_initial_d I e α N) : L = N :=
  hE.eq_of_same_members L N fun x => (h x).trans (g x).symm

end YesMetaZFC.SetTheory.Internal
