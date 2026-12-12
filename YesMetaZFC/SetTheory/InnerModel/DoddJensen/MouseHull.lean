import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterableCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 单测度鼠模型的 Σ₁ 生成条件

把临界点以下的一段序数连同有限序数参数取最小壳，再坍塌。取种子时包含
给定低序数的端点，保证坍塌后的生成界仍严格小于原像测度的临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_gen1_d / dj_gen1_m (ω D X U ρ p) in M using k, k.1, (kp_pair_l k) :=
  ⟪ρ ∈ D ∧ Finite_d(ω,p) ∧ (∀ i ∈ p, KP.ord0_sat_l(i)) ∧
    Ra_generated_d(ω,U,X,ρ,p)⟫

variable (k : M.Models KP) in
/-- 鼠模型的测度取它在载体上的实际谓词迹。 -/
set_predicate Dj_mouse1_d / dj_mouse1_m (ω D X U) in M using k :=
  ⟪Dj_stage0_d(D,X,U) ∧ Dj_iterable_d(D,X,U) ∧ U ⊆ X ∧ ∃ ρ p, Dj_gen1_d(ω,D,X,U,ρ,p)⟫

theorem Dj_gen1_d.parameter_mem_l {k : M.Models KP} {ω D X U ρ p : M.Domain}
    (h : Dj_gen1_d k ω D X U ρ p) : M.mem p X := by
  obtain_dep ⟨A,β,L,T,_,_,_,s,H⟩ := h.2.2.2
  exact H.2.1.1 p (H.1 p ((s p).mpr (.inr rfl)))

/-- 低于测度临界点的参数壳坍塌为实际可迭代的 Σ₁ 生成鼠模型。 -/
theorem Dj_iterable_d.mouse_core_l (Z : M.Models ZF) {ω D X U c A R γ p : M.Domain}
    (hw : M.IsOmega ω) (stage : Dj_stage_d D X U) (it : Dj_iterable_d (ZF.modelsKP Z) D X U)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (gd : M.mem γ D) (pX : M.mem p X) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p)
    (ord : ∀ x, M.mem x p → M.IsOrdinal x) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ d Y V j ρ u e S, M.SuccessorOf ρ γ ∧ Dj_mouse1_d k ω d Y V ∧ Dj_gen1_d k ω d Y V ρ u ∧
      ∃ sy : Dj_stage_model_d I Y V e V S,
        Spred_s1map_d I e S c R j sy.2.1 sx.2.1 ∧ Rd_entry_d d D j ∧ Rd_entry_d u p j ∧
          ∀ x, M.mem x ρ → Rd_entry_d x x j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,oa,hX⟩ := stage.level
  have hA := ja_value_trace_l K oa hX sx.1
  have tx := ja_value_trans_l K hA
  have og := stage.ordinal.mem gd
  obtain_dep ⟨ρ,oρ,sρ⟩ := KP.ordinal_successor_l k og
  have low : M.MemberSubset ρ D := fun x hx => ((sρ x).mp hx).elim (stage.ordinal.transitive γ gd x)
    (fun eq => (Z.1.eq_of_same_members x γ eq).symm ▸ gd)
  obtain_dep ⟨H,Y,V,j,b,core⟩ := ra_c1_exists_l Z hw oa hA sx.2 oρ.transitive
    (fun x hx => tx D stage.index x (low x hx)) pX
  obtain ⟨ob,hY,_⟩ := core.level
  have ty := ja_value_trans_l K hY
  obtain_dep ⟨u,e,S,β,L,T,sp,f,up,seed,oβ,order,gen⟩ := core.generated_l Z hw oa hA sx.2
  obtain_dep ⟨d,src,dd⟩ := stage.pullback_l Z sx ob hY sp f
  have g := f.s0_l I
  have fix x (hx : M.mem x ρ) : Rd_entry_d x x j := core.fixed x hx
  have sub : M.MemberSubset ρ d := fun x hx => (g.mem_l k sp sx.2 (fix x hx) dd).mpr (low x hx)
  have lt : M.mem ρ d := by
    rcases KP.ordinal_trichotomy_l k oρ src.ordinal with eq | lt | gt
    · exact (it_successor_not_limit_l Z.1 og (eq ▸ sρ) src.limit_l).elim
    · exact lt
    · exact (KP.mem_irrefl_d k d (sub d gt)).elim
  have sy : Dj_stage_model_d I Y V e V S :=
    ⟨ra_cut_iff_l.mpr fun x => ⟨fun hx => ⟨sp.2.1 x hx,hx⟩,And.right⟩,sp⟩
  have iter := it.pullback_l Z src stage sy sx g dd
  obtain_dep ⟨F,iso,inv,_⟩ := core.collapse
  obtain ⟨finite,ord',_⟩ := iso.ordinal_parameter_l Z hw ty ((inv p u).mp up) fin ord
  have hull : Dj_gen1_d k ω d Y V ρ u := ⟨lt,finite,ord',V,β,L,T,sy.1,oβ,order,seed,gen⟩
  exact ⟨d,Y,V,j,ρ,u,e,S,sρ,⟨dj_stage0_iff_l.mpr src,iter,sp.2.1,ρ,u,hull⟩,hull,sy,f,dd,up,fix⟩

end YesMetaZFC.SetTheory.InnerModel
