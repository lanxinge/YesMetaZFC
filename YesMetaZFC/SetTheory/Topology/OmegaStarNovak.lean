import YesMetaZFC.SetTheory.Topology.OmegaStar
import YesMetaZFC.SetTheory.CollectionChoice

/-! # Novák 界的闭无处稠密覆盖形式 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Os_nowhere_closed_d / os_nowhere_closed_m (P S τ F) in M :=
  ⟪Tp_closed_d(S,τ,F) ∧
    ∀ A ∈ P, (∃ p ∈ S, A ∈ p) → ∃ p ∈ S, A ∈ p ∧ p ∉ F⟫

/-- 没有大小不超过 θ 的闭无处稠密覆盖。 -/
set_predicate Os_novak_cover_d / os_novak_cover_m (θ P S τ) in M using I :=
  ⟪∀ D, Formula.satisfies_cardinalLessOrEqual_iff(D,θ) →
    (∀ F ∈ D, Os_nowhere_closed_d(P,S,τ,F)) → ∃ p ∈ S, ∀ F ∈ D, p ∉ F⟫

private set_predicate Os_compl_of_d / os_compl_of_m (S A V) in M :=
  ⟪∀ p, p ∈ V ↔ p ∈ S ∧ p ∉ A⟫

private theorem os_complement_family_l (Z : M.Models ZFC) {θ S D}
    (small : M.CardinalLessOrEqual I D θ) :
    ∃ E, M.CardinalLessOrEqual I E θ ∧
      ∀ V, M.mem V E ↔ ∃ A, M.mem A D ∧ Os_compl_of_d S A V := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 1 := {code := closedₛ os_compl_of_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have sat A V : φ.denote ρ A V ↔ Os_compl_of_d S A V := readₛ os_compl_of_sat_l ..
  obtain ⟨_,G,g,view⟩ := ZFC.collect_choice_l I Z φ ρ D (by
    intro A _
    exact (KP.difference_exists_d (ZF.modelsKP h) A S).imp fun V v => (sat A V).mpr v)
  obtain ⟨E,r⟩ := ZF.exists_range_of_setFunction h I g.1 g.2.1
  have view' V : M.mem V E ↔ ∃ A, M.mem A D ∧ Os_compl_of_d S A V := by
    refine (r V).trans ⟨fun ⟨A,av⟩ => ⟨A,g.input_mem_of_pairMember av,(sat A V).mp (view A V av)⟩,?_⟩
    rintro ⟨A,ad,v⟩
    obtain ⟨W,aw⟩ := (g.2.1 A).mp ad
    have w := (sat A W).mp (view A W aw)
    exact ⟨A,h.1.eq_of_same_members W V (fun x => (w x).trans (v x).symm) ▸ aw⟩
  have ge : M.IsSetFunctionFromTo I G D E :=
    ⟨g.1,g.2.1,fun A ad => ((g.2.1 A).mp ad).imp fun V av => ⟨(r V).mpr ⟨A,av⟩,av⟩⟩
  obtain ⟨f,hf⟩ := ZFC.surjection_bound_l I Z ge (fun V v =>
    ((r V).mp v).imp fun A av => ⟨g.input_mem_of_pairMember av,av⟩)
  obtain ⟨k,hk⟩ := small
  exact ⟨E,ZF.exists_compositionInjection h I hf hk,view'⟩

/-- 在 ω* 的 Stone 基上，闭无处稠密覆盖与稠密开集交互为补集。 -/
theorem os_novak_iff_cover_l (Z : M.Models ZFC) {ω θ P S τ} (space : Os_space_d I ω P S τ) :
    Os_novak_gt_d I θ P S τ ↔ Os_novak_cover_d I θ P S τ := by
  classical
  have cover {F U} (cl : Tp_closed_d S τ F) (u : Os_compl_of_d S F U) : M.mem U τ := by
    obtain ⟨_,V,vo,v⟩ := cl
    exact (ZFC.models_zf_l Z).1.eq_of_same_members V U (fun p => (v p).trans (u p).symm) ▸ vo
  constructor
  · intro bound D small closed
    obtain ⟨E,le,read⟩ := os_complement_family_l I Z (S := S) small
    obtain ⟨p,ps,pE⟩ := bound E le (by
      intro U ue
      obtain ⟨F,fd,u⟩ := (read U).mp ue
      have ⟨cl,nd⟩ := closed F fd
      exact ⟨cover cl u,fun A ap h => (nd A ap h).imp fun q ⟨qs,aq,qF⟩ => ⟨(u q).mpr ⟨qs,qF⟩,aq⟩⟩)
    refine ⟨p,ps,fun F fd => ?_⟩
    obtain ⟨U,u⟩ := KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l Z)) F S
    exact ((u p).mp (pE U ((read U).mpr ⟨F,fd,u⟩))).2
  · intro bound D small open'
    obtain ⟨E,le,read⟩ := os_complement_family_l I Z (S := S) small
    obtain ⟨p,ps,pE⟩ := bound E le (by
      intro F fe
      obtain ⟨U,ud,c⟩ := (read F).mp fe
      obtain ⟨uo,dense⟩ := open' U ud
      have op := (space.opens U).mp uo
      refine ⟨⟨fun x hx => ((c x).mp hx).1,U,uo,?_⟩,?_⟩
      · intro x
        refine ⟨fun xu => ⟨op.1 x xu,fun xf => ((c x).mp xf).2 xu⟩,?_⟩
        exact fun ⟨xs,no⟩ => Classical.byContradiction fun nu => no ((c x).mpr ⟨xs,nu⟩)
      · intro A ap hit
        obtain ⟨q,qu,aq⟩ := dense A ap hit
        exact ⟨q,op.1 q qu,aq,fun qf => ((c q).mp qf).2 qu⟩)
    refine ⟨p,ps,fun U ud => ?_⟩
    obtain ⟨F,c⟩ := KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l Z)) U S
    exact Classical.byContradiction fun no => pE F ((read F).mpr ⟨U,ud,c⟩) ((c p).mpr ⟨ps,no⟩)

end YesMetaZFC.SetTheory.Topology