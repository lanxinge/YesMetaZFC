import YesMetaZFC.SetTheory.FinitarySmall
import YesMetaZFC.SetTheory.FunctionSpaceConstruction

/-! # 保持大小的可数闭壳

沿不可数正则长度递增取闭包。每一步加入以前各行的所有可数列，
随后对给定的有限元运算封闭。最后一列的值域可数，所以在某个真前缀中已经出现。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω μ θ X A B T D K R i P H L F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z

private set_predicate Fc_omega_step_d / fc_omega_step_m (ω μ X A T K R Y) in M using I :=
  ⟪Y ⊆ X ∧ A ⊆ Y ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) ∧ Fc_closed_d(ω,T,K,Y) ∧
    ∃ P, (∀ x, x ∈ P ↔ Fc_seen_d(R,x)) ∧ P ⊆ Y ∧
      ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,ω,P) → f ∈ Y⟫

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (space : M.IsFunctionSpace I F ω μ) (fm : M.CardinalLessOrEqual I F μ)
    (lines : ∀ f, M.IsSetFunctionFromTo I f ω X → M.mem f X)
    (ax : M.MemberSubset A X) (am : M.CardinalLessOrEqual I A μ)
    (fn : M.IsSetFunctionFromTo I K D X) (tm : M.CardinalLessOrEqual I T μ)
include C hw inf space fm lines ax am fn tm

private theoremₛ fc_omega_step_l (im : M.MemberSubset i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ j B, M.PairMember I j B R → M.MemberSubset B X ∧ M.CardinalLessOrEqual I B μ) :
    ∃ Y, Fc_omega_step_d I ω μ X A T K R Y := by
  obtain_dep ⟨_,P,_,_,px,⟨u,pm⟩,seen⟩ := fc_prefix_l I C hw inf im seq rows
  obtainₛ U,sp := ⟪ω ⟶ P⟫ using I
  obtainₛ b,id := ⟪idₛ(ω)⟫ using I
  obtain_dep ⟨v,uv⟩ := ZF.exists_functionSpaceTransportInjection Z I sp space id pm
  obtain_dep ⟨w,wf⟩ := fm
  have um := ZF.exists_compositionInjection Z I uv wf
  have ux : M.MemberSubset U X := fun f h => lines f (((sp f).mp h).mono_target_l I px)
  obtainₛ B,union := ⟪A ∪ P⟫
  obtainₛ E,add := ⟪B ∪ U⟫
  have em := ZF.infinite_union_two_l I Z hw inf
    (ZF.infinite_union_two_l I Z hw inf am ⟨u,pm⟩ union) um add
  have ex : M.MemberSubset E X := fun x h =>
    ((add x).mp h).elim (fun l => ((union x).mp l).elim (ax x) (px x)) (ux x)
  obtain_dep ⟨_,_,Y,_,_,_,_,_,h⟩ := ZF.fc_hull_chain_l I Z hw (T := T) fn ex
  have by' : M.MemberSubset B Y := fun x l => h.1 x ((add x).mpr (.inl l))
  exact ⟨Y,h.2.1,fun x l => by' x ((union x).mpr (.inl l)),
    by balance [ZFC.fc_hull_bound_l],h.2.2.1,P,seen,fun x l => by' x ((union x).mpr (.inr l)),
    fun f l => h.1 f ((add f).mpr (.inr ((sp f).mpr l)))⟩

theoremₛ ZFC.fc_omega_hull_l (reg : M.IsRegularCardinal I θ) (wt : M.mem ω θ)
    (sub : M.MemberSubset θ μ) :
    ∃ H, M.MemberSubset A H ∧ M.MemberSubset H X ∧ M.CardinalLessOrEqual I H μ ∧
      Fc_closed_d I ω T K H ∧ ∀ f, M.IsSetFunctionFromTo I f ω H → M.mem f H := by
  let φ : BinarySchema 6 := {code := closedₛ (fc_omega_step_m (𝒞 := 𝒞)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest) }
  let ρ : Env M 6 := ⟨fun j => [ω,μ,X,A,T,K].get j,fun _ => X⟩
  have sat s y : φ.denote ρ s y ↔ Fc_omega_step_d I ω μ X A T K s y :=
    readₛ fc_omega_step_sat_l I Z.1 ..
  have read {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : M.PairMember I j Y R) :
      ∃ S, M.IsRestrictionOf I S R j ∧ Fc_omega_step_d I ω μ X A T K S Y := by
    obtain_dep ⟨S,res,sy⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨Y,jy⟩) Y jy
    exact ⟨S,res,(sat S Y).mp sy⟩
  have rows {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) j Y (jy : M.PairMember I j Y R) :
      M.MemberSubset Y X ∧ M.CardinalLessOrEqual I Y μ :=
    (read seq jy).elim fun _ h => ⟨h.2.1,h.2.2.2.1⟩
  have ot := reg.isCardinal.1
  obtain_dep ⟨R,rs⟩ := ZFC.transfinite_dependent_choice_l I C hw ot φ ρ (by
    intro i R it seq
    exact (fc_omega_step_l I C hw inf space fm lines ax am fn tm
      (fun j h => sub j (ot.transitive i it j h)) seq.1 (rows seq)).imp fun Y h => (sat R Y).mpr h)
  obtain_dep ⟨L,H,ran,un,hx,hm,seen⟩ := fc_prefix_l I C hw inf sub rs.1 (rows rs)
  obtain_dep ⟨Y,wy⟩ := (rs.1.2.2 ω).mp wt
  obtain_dep ⟨_,_,start⟩ := read rs wy
  refine ⟨H,fun x xa => (seen x).mpr ⟨ω,Y,wy,start.2.1 x xa⟩,hx,hm,
    ZF.fc_chain_closed_l I Z hw ot ⟨ω,wt⟩ rs.1 ran un ?_ ?_,?_⟩
  · intro i j B Y ij ib jy
    obtain_dep ⟨S,res,_,_,_,_,P,prior,py,_⟩ := read rs jy
    exact fun x xb => py x ((prior x).mpr ⟨i,B,(res.2 i B).mpr ⟨ij,ib⟩,xb⟩)
  · intro i B ib
    obtain_dep ⟨_,_,h⟩ := read rs ib
    exact h.2.2.2.1
  intro f ff
  obtainₛ U,r := ⟪ranₛ(f)⟫ via ff
  have uw := ZF.range_size_l I Z (hw.isOrdinal k) (ZF.exists_inclusionInjection Z I (fun _ h => h)) ff r
  have uh : M.MemberSubset U H := fun x xu => ((r x).mp xu).elim fun _ h => ff.output_mem_of_pairMember h
  obtain_dep ⟨i,it,low⟩ := fc_seen_bound_l I C reg wt rs.1 seen uh uw
  obtain_dep ⟨B,ib⟩ := (rs.1.2.2 i).mp it
  obtain_dep ⟨S,res,_,_,_,_,P,prior,_,step⟩ := read rs ib
  have up x (xu : M.mem x U) : M.mem x P := by
    obtain_dep ⟨j,ji,Y,jy,xy⟩ := low x xu
    exact (prior x).mpr ⟨j,Y,(res.2 j Y).mpr ⟨ji,jy⟩,xy⟩
  exact (seen f).mpr ⟨i,B,ib,step f ⟨ff.1,ff.2.1,fun n nw =>
    (ff.2.2 n nw).imp fun x h => ⟨up x ((r x).mpr ⟨n,h.2⟩),h.2⟩⟩⟩

end YesMetaZFC.SetTheory
