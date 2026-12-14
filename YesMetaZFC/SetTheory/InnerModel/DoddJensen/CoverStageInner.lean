import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageFrame

/-! # 把预选初段连同真实谓词拉回同一个逆坍塌

两者在同一个外部谓词上的截迹，故其原像也是同一个导出迹的限制。
只对较小载体断言之前取得的逐段迭代读回。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X U Y B j : M.Domain} {Φ : List Lr_formula}
variable {V W U' Y' X' W' L : M.Domain}

noncomputable def dj_layer_test : Lr_formula :=
  ⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include hw g

theoremₛ Dj_hull_map_d.inner_stage_l
    (read : dj_layer_test ∈ Φ)
    (wk : Lr_wide_d ω κ) (ok : M.mem ω κ)
    (xy : Rd_entry_d X Y j) (wv : Rd_entry_d W V j)
    (xy' : Rd_entry_d X' Y' j) (wu : Rd_entry_d W' U' j)
    (cut : Ra_cut_d L Y V) (piece : Ra_cut_d L Y' U') (le : M.MemberSubset Y' Y)
    (stage : Dj_local_stage_d k ω δ Y' U')
    (derived : Ra_cut_d U X W) (pos : Dj_club_positive_d κ W) :
    M.MemberSubset X' X ∧ M.MemberSubset W' W ∧
    Dj_core_d k ω X' ∧ Dj_core_d k ω W' ∧ Dj_iterable_d k κ X' W' ∧
    Ra_cut_d U X' W' ∧ Dj_club_positive_d κ W' ∧ Dj_cc_d ω κ W' ∧
    ∀ r, M.IsRestrictionOf I r j X' →
      Dj_frame_d k κ X' δ Y' r ∧ ∀ i, M.mem i κ → Rd_entry_d i i r := by
  have m := g.toLr_map_d
  obtain ⟨cx,cw,sub,it⟩ := g.stage_pull_l Z hw read stage (fun _ h => (piece.1 _ h).1) xy' wu
  have pull ⦃a b c d⦄ (ab : Rd_entry_d a b j) (cd : Rd_entry_d c d j)
      (bc : M.MemberSubset b d) : M.MemberSubset a c := by
    intro x xa
    obtain_dep ⟨y,step⟩ := m.value_l (m.trans _ (m.src_l ab) x xa)
    exact (m.mem_l Z hw step cd).mpr (bc y ((m.mem_l Z hw step ab).mp xa))
  have xle := pull xy' xy le
  have wle := pull wu wv (fun a h => cut.2 a (le a (piece.1 a h).1) (piece.1 a h).2)
  have good : Dj_club_positive_d κ W' := fun a h => pos a (wle a h)
  refine ⟨xle,wle,cx,cw,it,⟨fun a h => ⟨sub a h,(derived.1 a (wle a h)).2⟩,?_⟩,
    good,good.cc_l C hw g.limit.1 wk ok,
    fun _ h => g.stage_frame_l Z hw (it.stage_l Z) xy' h⟩
  intro x xx xu
  obtain_dep ⟨y,step⟩ := m.value_l (m.trans _ (m.src_l xy') x xx)
  have yw := (m.mem_l Z hw step wv).mp (derived.2 x (xle x xx) xu)
  exact (m.mem_l Z hw step wu).mpr (piece.2 y ((m.mem_l Z hw step xy').mp xx) (cut.1 y yw).2)

end YesMetaZFC.SetTheory.InnerModel
