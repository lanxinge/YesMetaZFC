import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 正则基数以下的小并 -/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cr_size_below_d / cr_size_below_m (κ f A i a) in M using I :=
  ⟪∃ X ∈ A, Formula.satisfies_orderedPairMem_iff(i,X,f) ∧ a ∈ κ ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,a)⟫

/-- 小族的各成员若都小于不可数正则基数，其实际并仍严格小于该基数。 -/
theorem regular_small_union_l (Z : M.Models ZFC) {ω κ A U μ}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (mk : M.mem μ κ) (size : M.CardinalLessOrEqual I A μ) (un : M.IsUnionOf U A)
    (small : ∀ X, M.mem X A → ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I X a) :
    ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I U a := by
  let h := ZFC.models_zf_l Z
  let ko := reg.isCardinal.1
  obtain ⟨δ,f,dk,dc,fb⟩ := ZF.small_enumeration_l I h reg.isCardinal mk size
  let ψ : BinarySchema 3 := {code := closedₛ (cr_size_below_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let σ := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push f |>.push A
  have sat i a : ψ.denote σ i a ↔ Cr_size_below_d I κ f A i a := readₛ cr_size_below_sat_l I h.1 ..
  obtain ⟨_,g,gf,gr⟩ := ZFC.collect_choice_l I Z ψ σ δ (by
    intro i id
    obtain ⟨X,xA,ix⟩ := fb.1.1.2.2 i id
    obtain ⟨a,ak,xa⟩ := small X xA
    exact ⟨a,(sat i a).mpr ⟨X,xA,ix,ak,xa⟩⟩)
  have gk : M.IsSetFunctionFromTo I g δ κ :=
    ⟨gf.1,gf.2.1,fun i id => (gf.2.2 i id).imp fun a h =>
      ⟨((sat i a).mp (gr i a h.2)).elim (fun _ h => h.2.2.1),h.2⟩⟩
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I gk.1 gk.2.1
  obtain ⟨b,bk,bound⟩ := (reg.range_bounded_of_domain_mem h I dk gk rr).exists_bound
  obtain ⟨a,ak,ai,ma,ba⟩ := ZF.common_cardinal_l I h ko wk mk bk
  obtain ⟨i,ii⟩ := size
  refine ⟨a,ak,ZFC.infinite_union_l I Z hw ai (by
    obtain ⟨j,jj⟩ := ma
    exact ZF.exists_compositionInjection h I ii jj) un ?_⟩
  intro X xA
  obtain ⟨i,hi,ix⟩ := fb.2 X xA
  obtain ⟨c,ck,ic⟩ := gk.2.2 i hi
  obtain ⟨Y,_,iy,_,ya⟩ := (sat i c).mp (gr i c ic)
  have eq := fb.1.1.1.2 i X Y ix iy
  subst Y
  have cb : M.MemberSubset c b := (bound c ((rr c).mpr ⟨i,ic⟩)).elim
    (fun e => e.symm ▸ fun _ => id) ((ko.mem bk).transitive c)
  obtain ⟨j,jj⟩ := ZF.exists_inclusionInjection h I cb
  obtain ⟨k,kk⟩ := ba
  obtain ⟨p,pp⟩ := ya
  obtain ⟨q,qq⟩ := ZF.exists_compositionInjection h I pp jj
  balance [ZF.exists_compositionInjection]

end YesMetaZFC.SetTheory.ZFC
