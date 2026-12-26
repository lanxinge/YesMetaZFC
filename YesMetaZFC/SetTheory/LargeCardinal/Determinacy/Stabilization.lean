import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.NoFlip
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseTest
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐坐标判据的有限稳定化

只在一个指定的 Woodin 坐标使用决定性。若再加任一单独的坐标仍有反例，
则在全部反例的集合上同时选择后继及正反应答。递缩方程给出一个通过首项
检验的逐位翻转集，和双滤子引理矛盾。无需在外部选取递减序列。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Tc_stable_d / tc_stable_m (ω η κ B) in M using J :=
  ⟪∃ i δ, Rd_entry_d(i,δ,η) ∧ ∀ X, X ⊆ B → tc_stage_sat_l(ω,κ,X) →
    tc_stage_sat_l(ω,δ,X) → tc_each_sat_l(ω,η,B,X)⟫

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Tc_start_d / tc_start_m (ω η κ B) in M using J :=
  ⟪Baire_d(ω,B) ∧ woodin_sat_l(κ) ∧ ∃ i, Rd_entry_d(i,κ,η)⟫

private theoremₛ tc_stable_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω η κ B} (h : Tc_start_d I ω η κ B) : Tc_stable_d I ω η κ B := by
  classical
  obtain ⟨base,wd,j,jk⟩ := h
  obtain ⟨w,_,hw,wk,reg,_⟩ := id wd
  have low := reg.isCardinal.1.transitive.memberSubset (hw.eq_l Z.1 base.1 ▸ wk)
  obtain ⟨F,E,V,L,R,g⟩ := alt_base_l Z base
  obtainₛ D,read := ⟪X ∈ 𝒫(B) | tc_stage_sat_l(ω,κ,X) ∧ ¬ tc_each_sat_l(ω,η,B,X)⟫ using I
  apply Classical.byContradiction
  intro no
  have counter i δ (row : Rd_entry_d i δ η) :
      ∃ Y, M.mem Y D ∧ Tc_stage_d I ω δ Y := by
    apply Classical.byContradiction
    intro none
    refine no ⟨i,δ,row,fun Y sub first test => ?_⟩
    exact Classical.byContradiction fun bad => none ⟨Y,(read Y).mpr ⟨sub,first,bad⟩,test⟩
  have next X (xd : M.mem X D) :
      ∃ Y f g, M.mem Y D ∧ Mm_gain_d false ω B X Y f ∧ Mm_gain_d true ω B X Y g := by
    obtain ⟨sub,first,fail⟩ := (read X).mp xd
    apply Classical.byContradiction
    intro stop
    refine fail ⟨sub,fun i δ row => ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨Y,yd,good⟩ := counter i δ row
    obtain ⟨f,h,ff,hh⟩ := tc_gain_l CM s onto g wd first ((read Y).mp yd).2.1 bad good
    exact stop ⟨Y,f,h,yd,ff,hh⟩
  obtain ⟨X,xd,xκ⟩ := counter j κ jk
  obtain ⟨o,empty,_⟩ := base.1.1.1
  obtain ⟨U,sol⟩ := mm_solution_l CM base empty next
  obtain ⟨A,_,test,flip⟩ := sol.payoff_l CM base empty s onto xd xκ
  exact tc_no_flip_l CM s onto base low empty test flip

/-- 在指定 Woodin 坐标已经有树的前提下，另一项固定检验就足以通过整族检验。 -/
theoremₛ tc_stable_l {ω η κ B j} (base : Baire_d I ω B) (wd : Woodin_d I κ)
    (row : Rd_entry_d j κ η) : Tc_stable_d I ω η κ B := by
  let ρ : Env M 4 := ⟨[ω,η,κ,B].get,fun _ => ω⟩
  let φ := tc_start_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  let ψ := tc_stable_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have valid (N : Structure.{u}) (z : N.Models ZFC) (s : Nat → N.Domain) (onto : Function.Surjective s)
      (ξ : Env N 4) (hyp : Formula.satisfies ξ φ) : Formula.satisfies ξ ψ := by
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
    exact (tc_stable_sat_l J z.1 ξ ..).mpr (tc_stable_countable_l z s onto ((tc_start_sat_l J z.1 ξ ..).mp hyp))
  have raw : Formula.satisfies ρ φ := (tc_start_sat_l I Z.1 ρ ..).mpr ⟨base,wd,j,row⟩
  exact (tc_stable_sat_l I Z.1 ρ ..).mp (FirstOrderSemantics.countable_consequence_l φ ψ
    (tc_start_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (tc_stable_m_freeClosed _ _ _ _ rfl rfl rfl rfl) valid CM ρ raw)

end YesMetaZFC.SetTheory.LargeCardinal
