import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 有限纤维满射的内部基数 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ff_union_d / ff_union_m (ω F) in M using I :=
  ⟪(∀ V ∈ F, finite_sat_l(ω,V)) →
    ∀ U, Formula.satisfies_isUnion_iff(U,F) → finite_sat_l(ω,U)⟫

theorem ZF.finite_union_family_l (Z : M.Models ZF) {ω F U} (hω : M.IsOmega ω)
    (ff : Finite_d I ω F) (f : ∀ V, M.mem V F → Finite_d I ω V) (u : M.IsUnionOf U F) :
    Finite_d I ω U := by
  let kp := ZF.modelsKP Z
  let φ : UnarySchema 1 := {code := closedₛ (ff_union_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat F : φ.denote ρ F ↔ Ff_union_d I ω F := readₛ ff_union_sat_l I Z.1 ..
  apply (sat F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F ff) f U u
  · intro e empty
    refine (sat e).mpr (fun _ U u => ZF.finite_empty_l I Z hω ?_)
    rintro x hx
    obtain ⟨V,ve,_⟩ := (u x).mp hx
    exact empty V ve
  · intro A a B _ ih ins
    refine (sat B).mpr (fun f U u => ?_)
    obtain ⟨V,v⟩ := KP.exists_union kp A
    have vf := (sat A).mp ih (fun S hs => f S ((ins S).mpr (.inl hs))) V v
    refine ZF.finite_union_l I Z hω vf (f a ((ins a).mpr (.inr rfl))) ?_
    intro x
    refine (u x).trans ⟨?_,?_⟩
    · rintro ⟨S,sb,xs⟩
      rcases (ins S).mp sb with sa | e
      · exact Or.inl ((v x).mpr ⟨S,sa,xs⟩)
      · exact Or.inr (e ▸ xs)
    · rintro (xv | xa)
      · obtain ⟨S,sa,xs⟩ := (v x).mp xv
        exact ⟨S,(ins S).mpr (.inl sa),xs⟩
      · exact ⟨a,(ins a).mpr (.inr rfl),xa⟩

/-- 从实际满射和实际纤维读出基数相等，包括可数情形。 -/
theorem ZFC.finite_fiber_card_l (Z : M.Models ZFC) {ω X Y f} (hω : M.IsOmega ω)
    (inf : ¬ Finite_d I ω X) (fn : M.IsSetFunctionFromTo I f X Y)
    (onto : M.IsSetSurjectiveOnto I f X Y)
    (small : ∀ y V, M.mem y Y →
      (∀ x, M.mem x V ↔ M.mem x X ∧ M.PairMember I x y f) → Finite_d I ω V) :
    M.Equinumerous I X Y := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let φ : BinarySchema 1 := {code := closedₛ (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2))}
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat y x : φ.denote ρ y x ↔ M.PairMember I x y f := readₛ Formula.satisfies_orderedPairMem_iff I ..
  obtain ⟨_,_,G,g,ok⟩ := ZF.fiber_function_l I h φ ρ Y X
  obtain ⟨D,d⟩ := ZF.exists_range_of_setFunction h I g.1 g.2.1
  have fiber {y V} (yv : M.PairMember I y V G) : ∀ x, M.mem x V ↔ M.mem x X ∧ M.PairMember I x y f :=
    fun x => (((ok y V).mp yv).2 x).trans (and_congr_right fun _ => sat y x)
  have gf : M.IsSetFunctionFromTo I G Y D :=
    ⟨g.1,g.2.1,fun y hy => (g.2.2 y hy).imp fun V v => ⟨(d V).mpr ⟨y,v.2⟩,v.2⟩⟩
  have on : M.IsSetSurjectiveOnto I G Y D :=
    fun V v => ((d V).mp v).imp fun y yv => ⟨g.input_mem_of_pairMember yv,yv⟩
  have fd V (vd : M.mem V D) : Finite_d I ω V := by
    obtain ⟨y,yv⟩ := (d V).mp vd
    balance [small, g.input_mem_of_pairMember, fiber]
  have union : M.IsUnionOf X D := by
    intro x
    refine ⟨?_,?_⟩
    · intro hx
      obtain ⟨y,hy,xy⟩ := fn.2.2 x hx
      obtain ⟨V,_,yv⟩ := g.2.2 y hy
      exact ⟨V,(d V).mpr ⟨y,yv⟩,(fiber yv x).mpr ⟨hx,xy⟩⟩
    · rintro ⟨V,vd,xv⟩
      obtain ⟨y,yv⟩ := (d V).mp vd
      exact ((fiber yv x).mp xv).1
  have yi : ¬ Finite_d I ω Y := fun yf => inf
    (ZF.finite_union_family_l I h hω (ZF.finite_image_l I h hω yf gf on) fd union)
  obtain ⟨κ,kc,j,jb⟩ := ZFC.cardinal_rep_l I Z Y
  have wκ : M.MemberSubset ω κ := by
    rcases KP.ordinal_trichotomy_l kp (hω.isOrdinal kp) kc.1 with eq | lt | gt
    · exact fun n hn => eq ▸ hn
    · exact kc.1.transitive ω lt
    · obtain ⟨k,hk⟩ := (show M.Equinumerous I κ Y from ⟨j,jb⟩).symm h I
      exact (yi ⟨κ,gt,k,hk.1⟩).elim
  have infκ : M.IsInfiniteCardinal I ω κ := ⟨kc,ZF.exists_inclusionInjection h I wκ⟩
  obtain ⟨b,hb⟩ := ZFC.surjection_bound_l I Z gf on
  obtain ⟨k,hk⟩ := (show M.Equinumerous I κ Y from ⟨j,jb⟩).symm h I
  obtain ⟨u,hu⟩ := ZFC.infinite_union_l I Z hω infκ (ZF.exists_compositionInjection h I hb hk.1) union (fun V hV => by
    obtain ⟨f,hf⟩ := ZF.finite_countable_l I h hω (fd V hV)
    obtain ⟨w,hw⟩ := infκ.2
    exact ZF.exists_compositionInjection h I hf hw)
  exact ZF.equinumerous_of_cardinalLessOrEqual h I (ZF.exists_compositionInjection h I hu jb.1)
    (ZFC.surjection_bound_l I Z fn onto)

end YesMetaZFC.SetTheory