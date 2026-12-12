import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverObstruction

/-! # 首个缺口的测度迹逃出每个 K 小集

若测度在前驱层上的迹能由 K 中的谓词给出，则可在 K 中重作该层。
高度小时这与层的大小矛盾。高度大时，后继不再产生新的低子集，
于是后继也能在 K 中重作，与第一处缺失矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ Q U a X V : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (pred : ∀ x, M.mem x U → M.MemberSubset x κ)
  (br : Dj_break_d k ω κ Q U a X V)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw wk pred br

omit hw wk pred br in
private theorem dj_level_image_l {f y B : D.Domain} {F : M.Domain}
    (fv : f.val = F) (yv : y.val = a) (lev : Ja_value_d f y B) : Ja_value_d F a B.val := by
  have im := dj_core_inner_l Z ω
  have image := Ja_value_d.image_l (M := D) (N := M) e im.inj im.full lev
  exact Eq.mp (congrArg (fun t => Ja_value_d F t B.val) yv)
    (Eq.mp (congrArg (fun z => Ja_value_d z y.val B.val) fv) image)

omit pred br in
private theorem dj_stable_step_l {F : M.Domain} (cf : Dj_core_d k ω F) (ok : M.IsOrdinal κ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ) (oa : M.IsOrdinal a) (lx : Ja_value_d F a X)
    (kx : M.mem κ X) (notSmall : ¬ Dj_small_d k ω κ X) :
    ∃ T, Ja_step_d F X T ∧ Dj_core_d k ω T ∧ M.TransitiveSet T ∧
      ∀ x, M.mem x T → M.MemberSubset x κ → M.mem x X := by
  have im := dj_core_inner_l Z ω
  let y : D.Domain := ⟨a, dj_core_ordinal_l Z a oa⟩
  let f : D.Domain := ⟨F, cf⟩
  have oy := (KP.kp_ord_image_l l k e im.inj im.full (a := y)).mpr oa
  obtain_dep ⟨w, d, μ, wo, _, ed, inf, dm, md⟩ := dj_ordinal_size_l C hw ok wk
  have od := (KP.kp_ord_image_l l k e im.inj im.full (a := d)).mpr (ed.symm ▸ ok)
  have pf : ∀ u, D.mem u f → D.MemberSubset u d := fun u uf t tu =>
    Eq.mpr (congrArg (M.mem t.val) ed) (pred u.val uf t.val tu)
  obtain_dep ⟨B, lb⟩ := ja_value_exists_l (ZF.models_kpi_l W) f y
  have bx : B.val = X := ja_value_unique_l K (dj_level_image_l C (ω := ω) (F := F) (a := a) rfl rfl lb) lx
  have large : ¬ D.CardinalLessOrEqual J B μ := by
    rintro ⟨_, bm⟩
    obtain_dep ⟨_, g⟩ := md
    have small := dj_core_small_l Z hw (a := B) (d := d) (ZF.exists_compositionInjection W J bm g)
    rw [bx, ed] at small
    exact notSmall small
  have kb : D.mem d B := by
    change M.mem d.val B.val
    rw [bx, ed]
    exact kx
  obtain_dep ⟨z, T, succ, lt, stable⟩ := ja_large_step_l (dj_core_zfc_l C hw) wo inf od dm pf oy lb kb large
  have out := dj_level_image_l C (ω := ω) (F := F) (a := z.val) rfl rfl lt
  have za : M.SuccessorOf z.val a := (image_successor_iff_l l Z.1 e im.inj im.full).mp succ
  have step := ja_successor_l K oa za lx out
  refine ⟨T.val, step, T.property, ja_value_trans_l K out, ?_⟩
  intro x xt xk
  let v : D.Domain := ⟨x, T.property.transitive_l Z xt⟩
  have sub : D.MemberSubset v d := fun i ix => Eq.mpr (congrArg (M.mem i.val) ed) (xk i.val ix)
  have xb : M.mem x B.val := stable v xt sub
  exact Eq.mp (congrArg (M.mem x) bx) xb

theorem Dj_break_d.outside_l {F : M.Domain} (cf : Dj_core_d k ω F) (fu : M.MemberSubset F U) :
    ¬ M.MemberSubset V F := by
  intro vf
  have same x (xx : M.mem x X) : M.mem x U ↔ M.mem x F :=
    ⟨fun xu => vf x (br.cut.2 x xx xu), fu x⟩
  have lx := ja_value_congr_l K br.ordinal br.level same
  obtain_dep ⟨T, step, ct, tr, stable⟩ := dj_stable_step_l C hw wk cf br.stage.ordinal
    (fun x xf => pred x (fu x xf)) br.ordinal lx br.stage.index br.large
  have actual : Ja_step_d U X T := by
    apply ja_step_congr_l K step
    intro t tt x xt
    exact ⟨fu x, fun xu => (same x (stable x (tr t tt x xt) (pred x xu))).mp xu⟩
  obtain_dep ⟨Y, R, _, next, ry, _, fresh, _⟩ := br.fresh
  exact fresh (ct.transitive_l Z (ja_step_unique_l K next actual ▸ ry))

theorem Dj_break_d.escape_l (amen : Dj_amen_d k ω κ U) {T : M.Domain} (small : Dj_small_d k ω κ T) :
    ∃ x, M.mem x V ∧ ¬ M.mem x T := by
  obtain_dep ⟨F, cf, cut⟩ := amen T small
  apply Classical.byContradiction
  intro none
  apply br.outside_l C hw wk pred cf (fun x hx => (cut.1 x hx).2)
  intro x xv
  exact cut.2 x (Classical.byContradiction fun nt => none ⟨x, xv, nt⟩) (br.cut.1 x xv).2

end YesMetaZFC.SetTheory.InnerModel
