import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 正则长度的共尾列给出目标共尾度 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cf_index_above_d / cf_index_above_m (κ f g i j) in M using I :=
  ⟪j ∈ κ ∧ ∃ x y, Formula.satisfies_orderedPairMem_iff(i,x,g) ∧
    Formula.satisfies_orderedPairMem_iff(j,y,f) ∧ x ∈ y⟫

/-- 若较短的共尾列存在，它在原列中要求的指标集既有界又无界。 -/
theorem cf_regular_length_l (Z : M.Models ZFC) {κ γ f} (reg : M.IsRegularCardinal I κ)
    (cf : M.IsCofinalOrdinalSequence I f κ γ) : M.IsCofinality I κ γ := by
  let h := ZFC.models_zf_l Z
  let ko := reg.isCardinal.1
  let go := cf.isLimitOrdinal.1
  refine ⟨reg.isCardinal,⟨f,cf⟩,?_⟩
  rintro μ ⟨g,gc⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP h) ko gc.isIncreasing.1.1.1 with e | km | mk
  · exact Or.inl e
  · exact Or.inr km
  apply False.elim
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I cf.isSetFunctionFromTo.1 cf.isSetFunctionFromTo.2.1
  obtain ⟨S,sr⟩ := ZF.exists_range_of_setFunction h I gc.isSetFunctionFromTo.1 gc.isSetFunctionFromTo.2.1
  let φ : BinarySchema 3 := {code := closedₛ (cf_index_above_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push f |>.push g
  have sat i j : φ.denote ρ i j ↔ Cf_index_above_d I κ f g i j := readₛ cf_index_above_sat_l I ..
  obtain ⟨_,F,ff,fr⟩ := ZFC.collect_choice_l I Z φ ρ μ (by
    intro i im
    obtain ⟨x,xγ,ix⟩ := gc.isSetFunctionFromTo.2.2 i im
    obtain ⟨y,yr,xy⟩ := ((cf.range_isCofinalSubset h.1 rr).2.2 x).mp xγ
    obtain ⟨j,jy⟩ := (rr y).mp yr
    exact ⟨j,(sat i j).mpr ⟨cf.isSetFunctionFromTo.input_mem_of_pairMember jy,x,y,ix,jy,xy⟩⟩)
  have fk : M.IsSetFunctionFromTo I F μ κ :=
    ⟨ff.1,ff.2.1,fun i im => (ff.2.2 i im).imp fun j hj => ⟨((sat i j).mp (fr i j hj.2)).1,hj.2⟩⟩
  obtain ⟨T,tr⟩ := ZF.exists_range_of_setFunction h I fk.1 fk.2.1
  obtain ⟨a,ak,bound⟩ := (reg.range_bounded_of_domain_mem h I mk fk tr).exists_bound
  obtain ⟨b,bk,ab⟩ := reg.isLimitOrdinal.2.2 a ak
  obtain ⟨y,yγ,by'⟩ := cf.isSetFunctionFromTo.2.2 b bk
  obtain ⟨x,xs,yx⟩ := ((gc.range_isCofinalSubset h.1 sr).2.2 y).mp yγ
  obtain ⟨i,ix⟩ := (sr x).mp xs
  obtain ⟨j,jk,ij⟩ := fk.2.2 i (gc.isSetFunctionFromTo.input_mem_of_pairMember ix)
  obtain ⟨_,x',y',ix',jy',xy'⟩ := (sat i j).mp (fr i j ij)
  have e := gc.isSetFunctionFromTo.1.2 i x x' ix ix'
  subst x'
  have jb := (bound j ((tr j).mpr ⟨i,ij⟩)).elim (fun e => e.symm ▸ ab) (fun ja => (ko.mem bk).transitive a ab j ja)
  have yy' := cf.isIncreasing.2 j jk b bk jb y' y jy' by'
  have oy := go.mem yγ
  exact KP.mem_irrefl_d (ZF.modelsKP h) y (oy.transitive x (oy.transitive y' yy' x xy') y yx)

end YesMetaZFC.SetTheory
