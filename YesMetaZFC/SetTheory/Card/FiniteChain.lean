import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 不可数正则长度的递增有限集列 -/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fc_stage_d / fc_stage_m (f F n i) in M using I :=
  ⟪∃ x S, Formula.satisfies_orderedPairMem_iff(n,x,f) ∧ Formula.satisfies_orderedPairMem_iff(i,S,F) ∧ x ∈ S⟫

/-- 若并中有可数无穷多个点，它们出现的阶段有共同界，因而同时落入一个有限成员。 -/
theorem finite_chain_union_l (Z : M.Models ZFC) {ω κ F U} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (dom : M.IsDomainOf I κ F)
    (view : ∀ x, M.mem x U ↔ ∃ i S, M.PairMember I i S F ∧ M.mem x S)
    (fin : ∀ i S, M.PairMember I i S F → Finite_d I ω S)
    (mono : ∀ i j S T, M.mem i j → M.PairMember I i S F → M.PairMember I j T F → M.MemberSubset S T) :
    Finite_d I ω U := by
  let h := models_zf_l Z
  let kp := ZF.modelsKP h
  apply Classical.byContradiction
  intro no
  obtain ⟨ν,nc,g,gb⟩ := cardinal_rep_l I Z U
  have wo := hw.isOrdinal kp
  have wn : M.MemberSubset ω ν := by
    rcases KP.ordinal_trichotomy_l kp wo nc.1 with e | lt | gt
    · exact e ▸ fun _ => id
    · exact nc.1.transitive ω lt
    · obtain ⟨G,GG⟩ := ZF.exists_inverseBijection h I gb
      exact (no ⟨ν,gt,G,GG.1⟩).elim
  obtain ⟨p,pi⟩ := ZF.exists_inclusionInjection h I wn
  obtain ⟨f,ff,fr⟩ := ZF.exists_compositionFunction h I pi.1 gb.1.1
  have fi : M.IsSetInjectionFromTo I f ω U := ⟨ff,fun i j x ix jx => by
    obtain ⟨_,a,ia,ax⟩ := (fr i x).mp ix
    obtain ⟨_,b,jb,bx⟩ := (fr j x).mp jx
    have e := gb.1.2 a b x ax bx
    subst b
    exact pi.2 i j a ia jb⟩
  let φ : BinarySchema 2 := {code := closedₛ (fc_stage_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 2 := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push F
  have sat n i : φ.denote ρ n i ↔ Fc_stage_d I f F n i := readₛ fc_stage_sat_l I ..
  obtain ⟨D,df,dr⟩ := uniformize_formula_l I Z φ ρ (X := ω) (Y := κ) (by
    intro n nw
    obtain ⟨x,xu,nx⟩ := ff.2.2 n nw
    obtain ⟨i,S,iS,xS⟩ := (view x).mp xu
    exact ⟨i,(dom i).mpr ⟨S,iS⟩,(sat n i).mpr ⟨x,S,nx,iS,xS⟩⟩)
  obtain ⟨b,bk,db⟩ := ZF.ord_range_bound_l I h reg wk (ZF.exists_inclusionInjection h I (fun _ => id)) df
  obtain ⟨B,bB⟩ := (dom b).mp bk
  have into : M.IsSetInjectionFromTo I f ω B := by
    refine ⟨⟨ff.1,ff.2.1,fun n nw => ?_⟩,fi.2⟩
    obtain ⟨i,ib,ni⟩ := db.2.2 n nw
    obtain ⟨x,S,nx,iS,xS⟩ := (sat n i).mp (dr n i ni)
    exact ⟨x,mono i b S B ib iS bB x xS,nx⟩
  obtain ⟨m,mw,Q,q⟩ := fin b B bB
  exact (ZF.cardinal_not_le_member_l I h (ZF.omega_cardinal_l I h hw) mw (ZF.exists_compositionInjection h I into q)).elim

end YesMetaZFC.SetTheory.ZFC

