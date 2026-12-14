import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLastStep
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstPower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHereditary

/-! # 最后一步产生低部以外子集时，第一个超幂仍良基

生成层的每个元素有同层的小传递包。成员矩阵的正确性把整个生成层逐点送进
逆坍塌的定义域。它的非低部子集在第一超幂中保留，故后继仍有迭代停点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U a X V : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))

theoremₛ Dj_last_d.successor_l {t} (ut : t.val = τ) (card : D.IsCardinal J t)
    (h : Dj_lift_d k ω μ δ κ τ η B j A Φ) (u : Ed_filter_d I j κ κ U)
    (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
    (br : Dj_break_d k ω κ Q U a X V) (last : Dj_last_d k ω κ U a X V) :
    M.MemberSubset X A ∧ ∃ d Y W f, Dj_succ_d κ X V d Y W f ∧
      Dj_stage_d d Y W ∧ M.mem κ d ∧ ¬ Dj_iterable_d k d Y W := by
  let v : D.Domain := ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩
  have into : M.MemberSubset X A := by
    intro x xx
    obtain_dep ⟨T, tx, tr, xt⟩ := ja_transitive_enclosure_l Z br.level xx
    have ta := (h.transitive_l Z hw ut card (a := v) h.above sq agree tr (last.2.1 T tx)).1
    exact h.transLevel T ta x xt
  obtain_dep ⟨d, Y, W, f, step⟩ := br.stage.seed_successor_l Z hw h.toLr_map_d h.move h.upper u
    (fun x xx => h.subLevel x (into x xx)) (fun x xv => (br.cut.1 x xv).2)
  obtain ⟨st, kd, _⟩ := dj_succ_stage_l Z br.stage step
  obtain_dep ⟨x, _, xv, out, _⟩ := last.2.2.1
  have sub := br.stage.ultra.base.bounds x xv
  have xy := (step.subsets_l Z br.stage sub).mp (br.cut.1 x xv).1
  exact ⟨into, d, Y, W, f, step, st, kd, fun it =>
    out (it.subset_lower_l Z xy (fun i hi => st.ordinal.transitive κ kd i (sub i hi)))⟩

end YesMetaZFC.SetTheory.InnerModel
