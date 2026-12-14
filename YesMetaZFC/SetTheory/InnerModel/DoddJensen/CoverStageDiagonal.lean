import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleTop
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageReplay

/-! # 用同一逆坍塌分开 E 与 κ 层的所有迭代

K 中一个可注入 δ 的载体不能含有 K 中的全部 δ 子集。先在 K 内
用 Cantor 定理找漏项，再对 F=Hτ 的有界公式取原像。此论证不要求
K 是背景的真类模型，也不把背景和 K 的幂集等同。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ η τ B j A Q U S P E F X Y T : M.Domain}
  {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
variable (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ od⟩ : D.Domain)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ ot⟩ : D.Domain)
variable (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
include od ot hw g

private set_predicate Dj_omits_d / dj_omits_m (A S P) in M using (Extensional M) :=
  ⟪∃ x ∈ A, x ⊆ S ∧ ¬ x ∈ P⟫

theoremₛ Dj_reduction_d.diagonal_l {y : D.Domain}
    (ct : D.IsCardinal J t) (small : D.CardinalLessOrEqual J y d)
    (xy : Rd_entry_d X y.val j) :
    ∃ x, M.mem x E ∧ M.MemberSubset x κ ∧ ¬ M.mem x X := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have lt := (KP.kp_limit_image_l l k ι im.inj im.full (a := t)).mpr lim
  have out : ∃ z : D.Domain, D.MemberSubset z d ∧ ¬ D.mem z y := by
    apply Classical.byContradiction
    intro none
    obtain_dep ⟨L,pow⟩ := ZF.exists_powerSet W d
    have ly : D.MemberSubset L y := fun z zl =>
      Classical.byContradiction fun n => none ⟨z,(pow z).mp zl,n⟩
    obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection W J ly
    obtain_dep ⟨_,inj⟩ := small
    have less := ZF.cardinalLess_powerSet W J pow
    exact less.2 (ZF.equinumerous_of_cardinalLessOrEqual W J less.1
      (ZF.exists_compositionInjection W J inc inj))
  obtain_dep ⟨z,zd,zy⟩ := out
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
  have dh := ZF.h_ordinal_l J W lt hh (show D.mem d t from dt)
  have zh := ZF.h_subsets_l J W lt hh dh z zd
  have zf := (g.targetPart z.val).mpr ((dj_region_l Z hw hh z.val).mp zh)
  have sub : M.MemberSubset z.val δ := KP.kp_sub_image_l (M := D) (N := M)
    (Subtype.val : D.Domain → M.Domain) im.full zd
  let φ := dj_omits_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔ Dj_omits_d a b c := dj_omits_sat_l (ρ a b c) .newest (.bound 1) (.bound 2)
  have tr := g.toLr_map_d.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.existsMem _ (.conj (.atom ..) (.neg (.mem ..)))) (ρ E κ X) (ρ F δ y.val)
    (Fin.cases g.part (Fin.cases g.move (fun _ => xy)))
  exact (sat E κ X).mp (tr.mpr ((sat F δ y.val).mpr
    ⟨z.val,zf,sub,zy⟩))

theoremₛ Dj_reduction_d.diagonal_iterates_l {y : D.Domain}
    (ct : D.IsCardinal J t) (small : D.CardinalLessOrEqual J y d)
    (xy : Rd_entry_d X y.val j) :
    ∃ x, M.mem x E ∧ M.MemberSubset x κ ∧ ¬ M.mem x X ∧
      ∀ ⦃V i b N L⦄, Dj_iterate_d k κ X V i b N L → ¬ M.mem x N := by
  obtain_dep ⟨x,xe,xk,nx⟩ := g.diagonal_l Z hw od ot ct small xy
  exact ⟨x,xe,xk,nx,fun {_ _ _ _ _} iter xn => nx ((iter.subsets_l Z xk).mpr xn)⟩

end YesMetaZFC.SetTheory.InnerModel
