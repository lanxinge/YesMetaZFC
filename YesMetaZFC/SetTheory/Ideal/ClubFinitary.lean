import YesMetaZFC.SetTheory.Ideal.ClubFiltration
import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.FinitaryHullStep
import YesMetaZFC.SetTheory.FinitaryDirected

/-! # 连续小集列上对有限元运算封闭的 club -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω κ X F G T D μ δ V n f : M.Domain}

private set_predicate Oc_closed_step_d / oc_closed_step_m (ω T G F i j) in M using I :=
  ⟪i ∈ j ∧ ∃ A B, Formula.satisfies_orderedPairMem_iff(i,A,F) ∧
    Formula.satisfies_orderedPairMem_iff(j,B,F) ∧ ∀ x, Fc_value_d(ω,T,G,A,x) → x ∈ B⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω) (fil : Oc_filtration_d I κ X F)
include Z hw fil

/-- 极限项的任意内部有限参数列落在一个较早项里。 -/
theoremₛ Oc_filtration_d.finite_l (ok : M.IsOrdinal κ) (lim : M.IsLimitOrdinal δ) (dv : M.PairMember I δ V F)
    (nw : M.mem n ω) (fn : M.IsSetFunctionFromTo I f n V) :
    ∃ i A, M.mem i δ ∧ M.PairMember I i A F ∧ M.IsSetFunctionFromTo I f n A := by
  letₛ B := ⟪ranₛ(F)⟫ using I via fil.1,fil.2.1
  obtainₛ U,read := ⟪A ∈ B | ∃ i ∈ δ, Formula.satisfies_orderedPairMem_iff(i,A,F)⟫ using I
  have row A : M.mem A U ↔ ∃ i, M.mem i δ ∧ M.PairMember I i A F :=
    (read A).trans (and_iff_right_of_imp fun ⟨i,_,ia⟩ => (hB A).mpr ⟨i,ia⟩)
  haveₛ⟨i,id'⟩ := lim.2.1
  haveₛ⟨A,ia⟩ := (fil.2.1 _).mp
    (ok.transitive _ ((fil.2.1 _).mpr ⟨V,dv⟩) _ id')
  have union : M.IsUnionOf V U := by
    intro x
    refine (fil.2.2.2.2.1 δ V lim dv x).trans ⟨?_,?_⟩
    · rintro ⟨j,jd,W,jw,xw⟩
      exact ⟨W,(row _).mpr ⟨j,jd,jw⟩,xw⟩
    rintro ⟨W,wu,xw⟩
    haveₛ⟨j,jd,jw⟩ := (row _).mp wu
    exact ⟨j,jd,W,jw,xw⟩
  have directed W Y (wu : M.mem W U) (yu : M.mem Y U) :
      ∃ E, M.mem E U ∧ M.MemberSubset W E ∧ M.MemberSubset Y E := by
    haveₛ⟨a,ad,aw⟩ := (row _).mp wu
    haveₛ⟨b,bd,by'⟩ := (row _).mp yu
    rcases lim.1.compare_eq_l Z.1 ad bd with eq | lt | gt
    · subst b
      obtain rfl := fil.1.2 a W Y aw by'
      exact ⟨_,wu,(fun _ h => h),(fun _ h => h)⟩
    · exact ⟨Y,yu,fil.2.2.2.1 a b W Y lt aw by',fun _ h => h⟩
    exact ⟨W,wu,(fun _ h => h),fil.2.2.2.1 b a Y W gt by' aw⟩
  haveₛ⟨W,wu,bound⟩ := ZF.fc_directed_fseq_l I Z hw ⟨A,(row _).mpr ⟨i,id',ia⟩⟩ union directed n nw f fn
  haveₛ⟨j,jd,jw⟩ := (row _).mp wu
  exact ⟨j,W,jd,jw,bound⟩

/-- 正则不可数长度的连续小集列，在一个 club 上对给定的有限元规则封闭。
只要求规则的指标集大小低于 κ。 -/
theoremₛ Oc_filtration_d.closed_club_l (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (mk : M.mem μ κ) (small : M.CardinalLessOrEqual I T μ)
    (fn : M.IsSetFunctionFromTo I G D X) :
    ∃ Γ, Oc_club_d κ Γ ∧ ∀ δ V, M.mem δ Γ → M.PairMember I δ V F →
      M.IsLimitOrdinal δ ∧ Fc_closed_d I ω T G V := by
  have ok := reg.isCardinal.1
  let φ : BinarySchema 4 := {code := closedₛ set! (j i ω T G F) ⟪⌜oc_closed_step_m (𝒞 := 𝒞)⌝ₚ(ω,T,G,F,i,j)⟫}
  let ρ := envₛ[ω,T,G,F]
  have sat i j : φ.denote ρ i j ↔ Oc_closed_step_d I ω T G F i j := readₛ oc_closed_step_sat_l I (hExt := Z.1) ..
  have total i (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ φ.denote ρ i j := by
    haveₛ⟨A,ia⟩ := (fil.2.1 _).mp ik
    haveₛ⟨sub,a,ak,size⟩ := fil.2.2.1 i A ia
    haveₛ⟨τ,tk,inf,⟨f,mf⟩,⟨g,ag⟩⟩ := ZF.common_cardinal_l I Z ok wk mk ak
    haveₛ⟨t,ts⟩ := small
    haveₛ⟨v,vs⟩ := size
    haveₛ⟨W,step,wx⟩ := ZF.fc_step_exists_l I Z (ω := ω) (T := T) fn sub
    have count := ZF.fc_step_partial_bound_l I Z hw inf fn (ZF.exists_compositionInjection Z I ts mf)
      (ZF.exists_compositionInjection Z I vs ag) step
    haveₛ⟨b,B,bk,bb,wb⟩ := oc_filtration_bound_l I Z reg fil wx tk count
    haveₛ⟨r,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ok ik bk
    haveₛ⟨j,jk,rj⟩ := reg.isLimitOrdinal.2.2 r (mx.mem ik bk)
    haveₛ⟨Y,jy⟩ := (fil.2.1 _).mp jk
    have lt := (ok.mem jk).transitive _ rj
    have ij := mx.left_mem_or_eq.elim (lt _) (fun h => h.symm ▸ rj)
    have bj := mx.right_mem_or_eq.elim (lt _) (fun h => h.symm ▸ rj)
    exact ⟨j,jk,(sat i j).mpr ⟨ij,A,Y,ia,jy,fun x hit =>
      fil.2.2.2.1 _ _ _ _ bj bb jy _ (wb _ ((step _).mpr (.inr hit)))⟩⟩
  haveₛ⟨Γ,club,all⟩ := oc_progress_club_l I Z hw wk reg φ ρ total (fun _ _ _ h => ((sat _ _).mp h).1)
  refine ⟨Γ,club,?_⟩
  intro δ V dg dv
  have ⟨lim,close⟩ := all _ dg
  refine ⟨lim,?_⟩
  rintro x ⟨n,s,t,p,nw,sf,tt,key,px⟩
  haveₛ⟨a,A,ad,aa,bound⟩ := fil.finite_l I Z hw ok lim dv nw sf
  haveₛ⟨i,_,ai,j,jd,step⟩ := close a ad
  haveₛ⟨_,B,Y,ib,jy,larger⟩ := (sat i j).mp step
  exact fil.2.2.2.1 j δ Y V jd jy dv _ (larger x
    ⟨n,s,t,p,nw,bound.mono_target_l I (fil.2.2.2.1 a i A B ai aa ib),tt,key,px⟩)

end YesMetaZFC.SetTheory.Ideal
