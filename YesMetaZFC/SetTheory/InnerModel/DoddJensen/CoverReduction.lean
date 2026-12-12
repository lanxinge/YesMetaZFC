import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinality
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindow

/-! # 把最小覆盖反例归结为缺失关系或完整测度迹

两个分支共用同一临界点和同一逆坍塌。后继重合时单独保留可数共尾的可能。
其余情形得到一个高度至多为 K 后继、共尾度不可数的可迭代极限层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ X U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theorem Dj_cutoff_d.height_l {d t : D.Domain} (next : D.IsHartogsNumber J t d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) : M.MemberSubset b t.val := by
  intro i ib
  have im := dj_core_inner_l Z ω
  have oi := cut.limit.1.mem ib
  let a : D.Domain := ⟨i, dj_core_ordinal_l Z i oi⟩
  obtain_dep ⟨T, lt⟩ := ja_value_exists_l K U i
  have small := cut.before i ib T lt
  have sm := small.sub_l Z hw (cut.iterable.stage_l Z).ordinal a.property (ja_value_ordinals_l K oi lt)
  exact (next.2 a ((KP.kp_ord_image_l l k Subtype.val im.inj im.full).mpr oi)).mpr
    (dj_small_core_l Z hw (a := a) (d := d) sm)

def Dj_missing_d (k : M.Models KP) (ω κ Q A : M.Domain) : Prop :=
  ∃ R, Dj_core_d k ω R ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R A

theorem Dj_failure_d.reduce_l (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
    (hd : M.IsHartogsNumber I δ μ) (h : Dj_failure_d k ω μ τ X) (no : ¬ Im_measurable_d Z)
    (Φ : List Lr_formula) :
    ∃ κ η B j A Q U, Dj_lift_d k ω μ δ κ τ η B j A Φ ∧
      M.IsCartesianProduct I Q κ κ ∧ Ed_filter_d I j κ κ U ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ Lr_wide_d ω κ ∧
      (Dj_missing_d k ω κ Q A ∨
        Dj_agree_d k ω κ Q A ∧ Dj_amen_d k ω κ U ∧
        ∃ d t : D.Domain, d.val = κ ∧ D.IsRegularCardinal J d ∧ D.IsHartogsNumber J t d ∧
          ((t.val = η ∧ ¬ Lr_wide_d ω η ∧ D.IsHartogsNumber J
            ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩ ⟨δ, dj_core_ordinal_l Z δ hd.1⟩) ∨
          (Lr_wide_d ω t.val ∧ ∃ a H V b Y, Dj_break_d k ω κ Q U a H V ∧ Dj_cc_d ω κ V ∧
            Dj_cutoff_d k ω κ U V b Y ∧ Lr_wide_d ω b ∧ M.MemberSubset b t.val ∧ M.MemberSubset b a ∧
            ∀ p, M.mem p H → (M.MemberSubset p κ ∨ M.MemberSubset p Q) → M.mem p Y))) := by
  obtain_dep ⟨c, κ, η, σ, B, j, A, Q, U, cd, g, sq, u, cover, _, wide, cases', next⟩ :=
    h.window_l C hw inf wm hd no Φ
  refine ⟨κ, η, B, j, A, Q, U, g, sq, u, cover, wide, ?_⟩
  by_cases missing : Dj_missing_d k ω κ Q A
  · exact .inl missing
  have agree : Dj_agree_d k ω κ Q A := fun p cp loc =>
    Classical.byContradiction fun miss => missing ⟨p, cp, loc, miss⟩
  have amen := g.amen_l Z hw u sq agree
  have reg := g.regular_l Z hw sq agree
  obtain_dep ⟨t, r, ts, rk, nr⟩ := next agree
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩
  have eq : r = d := Subtype.ext rk
  have n : D.IsHartogsNumber J t d := eq ▸ nr
  refine .inr ⟨agree, amen, d, t, rfl, reg, n, ?_⟩
  by_cases ws : Lr_wide_d ω σ
  · have wk := g.limit.1.transitive μ g.lower ω wm
    have wt : Lr_wide_d ω t.val := ts.symm ▸ ws
    obtain_dep ⟨a, H, V, br⟩ := g.break_l C hw inf u sq agree no
    have cc := g.trace_cc_l C hw u sq agree no wk wide n wt (V := V) (fun x hx => (br.cut.1 x hx).2)
      (fun x hx => br.old x (br.cut.1 x hx).1 (.inl (br.stage.ultra.base.bounds x hx)))
    obtain_dep ⟨b, Y, ba, cut, all⟩ := br.cutoff_l C hw wk sq (fun x hx => ((u x).mp hx).1) amen cc
    obtain_dep ⟨_, _, en⟩ := dj_core_enum_l C hw no wk reg.isCardinal n
    exact .inr ⟨wt, a, H, V, b, Y, br, cc, cut, cut.wide_l C en wt, cut.height_l C hw n, ba, all⟩
  · obtain ⟨ct, se⟩ := cases'.resolve_right (fun h => ws h.2.2)
    have eq' : c = (⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩ : D.Domain) := Subtype.ext ct
    exact .inl ⟨ts.trans se, se ▸ ws, eq' ▸ cd⟩

end YesMetaZFC.SetTheory.InnerModel
