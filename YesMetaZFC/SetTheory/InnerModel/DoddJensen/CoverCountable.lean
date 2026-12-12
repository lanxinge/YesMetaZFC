import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverIntersection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverObstruction

/-! # 从核心模型幂集的枚举取得可数交

用 K 自己计算的 κ⁺ 编号临界点的全部 K 子集。若这个序数在背景中
没有可数共尾列，就可在某个严格初段内同时找到给定的可数多个下标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U V : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- K 幂集的编号把 K 小族和严格有界的指标族相互转化。 -/
structure Dj_enum_d (k : M.Models KP) (ω κ σ P f : M.Domain) : Prop where
  ordinal : M.IsOrdinal σ
  power : Dj_power_d k ω κ P
  graph : Fn0_d P σ f
  below : ∀ b, M.mem b σ → ∃ T, Dj_small_d k ω κ T ∧
    ∀ x i, Rd_entry_d x i f → M.mem i b → M.mem x T
  bound : ∀ T, Dj_small_d k ω κ T → ∃ b, M.mem b σ ∧
    ∀ x, M.mem x T → ∀ i, Rd_entry_d x i f → M.mem i b

theorem dj_core_enum_l {d t : D.Domain} (no : ¬ Im_measurable_d Z) (wk : M.mem ω d.val)
    (card : D.IsCardinal J d) (next : D.IsHartogsNumber J t d) :
    ∃ P f, Dj_enum_d k ω d.val t.val P f := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun z => M.mem z d.val) eq) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  obtain_dep ⟨P, pow⟩ := ZF.exists_powerSet W d
  obtain_dep ⟨f, bij⟩ := dj_core_gch_l C hw no w d P t wo inf pow next
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next
  have ff := KP.kp_function_from_to_image_l l k e im.inj im.full bij.1.1
  have edge (x i : D.Domain) : Rd_entry_d x i f ↔ Rd_entry_d x.val i.val f.val :=
    image_entry_iff_l (M := D) (N := M) Subtype.val im.inj im.full (KP.exists_pair l) Z.1 x i f
  refine ⟨P.val, f.val, (KP.kp_ord_image_l l k e im.inj im.full).mp next.1, ?_, fn0_of_function_l k ff, ?_, ?_⟩
  · intro x
    constructor
    · intro xp
      let y : D.Domain := ⟨x, P.property.transitive_l Z xp⟩
      exact ⟨fun i ix => ((pow y).mp xp) ⟨i, y.property.transitive_l Z ix⟩ ix, y.property⟩
    · rintro ⟨xd, cx⟩
      exact (pow ⟨x, cx⟩).mpr (fun i hi => xd i.val hi)
  · intro b bt
    let a : D.Domain := ⟨b, t.property.transitive_l Z bt⟩
    have sub := (next.1.transitive a bt)
    obtain_dep ⟨_, ab⟩ := (next.2 a (next.1.mem bt)).mp bt
    obtain_dep ⟨q, qb, inv⟩ := ZF.exists_inverseBijectionWithPairs W J bij
    obtain_dep ⟨r, res⟩ := ZF.exists_restriction W J q a
    have fr := res.isSetFunctionFromTo qb.1.1 sub
    obtain_dep ⟨T, ran⟩ := ZF.exists_range_of_setFunction W J fr.1 fr.2.1
    have size := ZF.range_size_l J W card.1 ⟨_, ab⟩ fr ran
    refine ⟨T.val, dj_core_small_l Z hw (a := T) (d := d) size, ?_⟩
    intro x i xi ib
    let y : D.Domain := ⟨x, P.property.transitive_l Z (ff.input_mem_of_pairMember xi)⟩
    let v : D.Domain := ⟨i, a.property.transitive_l Z ib⟩
    exact (ran y).mpr ⟨v, (res.2 v y).mpr ⟨ib, (inv v y).mpr ((edge y v).mpr xi)⟩⟩
  · intro T sm
    let u : D.Domain := ⟨T, sm.1⟩
    obtain_dep ⟨L, cut⟩ := KP.intersection_exists_d l u P
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection W J (source := L) (target := u)
      (fun y hy => ((cut y).mp hy).1)
    obtain_dep ⟨_, inj⟩ := dj_small_core_l Z hw (a := u) (d := d) sm
    obtain_dep ⟨r, part⟩ := ZF.exists_restriction W J f L
    have fn := part.isSetFunctionFromTo bij.1.1 (fun y hy => ((cut y).mp hy).2)
    have dt := (next.2 d card.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
    obtain_dep ⟨b, bt, low⟩ := ZF.ord_range_bound_l J W reg dt (ZF.exists_compositionInjection W J inc inj) fn
    refine ⟨b.val, bt, ?_⟩
    intro x xt i xi
    let y : D.Domain := ⟨x, sm.1.transitive_l Z xt⟩
    let v : D.Domain := ⟨i, t.property.transitive_l Z (ff.output_mem_of_pairMember xi)⟩
    have yl := (cut y).mpr ⟨xt, ff.input_mem_of_pairMember xi⟩
    exact low.output_mem_of_pairMember ((part.2 y v).mpr ⟨yl, (edge y v).mpr xi⟩)

theorem dj_core_family_l {d t : D.Domain} (no : ¬ Im_measurable_d Z) (wk : M.mem ω d.val)
    (card : D.IsCardinal J d) (next : D.IsHartogsNumber J t d) (wide : Lr_wide_d ω t.val)
    {F : M.Domain} (fn : Fn0_d ω V F)
    (fam : ∀ x, M.mem x V → Dj_core_d k ω x ∧ M.MemberSubset x d.val) :
    ∃ T, Dj_small_d k ω d.val T ∧ ∀ i x, Rd_entry_d i x F → M.mem x T := by
  obtain_dep ⟨P, f, en⟩ := dj_core_enum_l C hw no wk card next
  have vp : M.MemberSubset V P := fun x hx => (en.power x).mpr (fam x hx).symm
  obtain_dep ⟨g, gf, comp⟩ := ZF.exists_compositionFunction Z I
    (fn0_function_l k (fn.mono_target_l vp)) (fn0_function_l k en.graph)
  obtain_dep ⟨b, bt, bound⟩ := wide g (fn0_of_function_l k gf)
  obtain_dep ⟨T, small, low⟩ := en.below b bt
  refine ⟨T, small, ?_⟩
  intro i x ix
  obtain_dep ⟨v, _, xv⟩ := en.graph.2.1 x (vp x (fn.bound_l ix).2)
  exact low x v xv (bound i v ((comp i v).mpr ⟨(fn.bound_l ix).1, x, ix, xv⟩))

theorem Dj_lift_d.trace_cc_l (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (u : Ed_filter_d I j κ κ U) (sq : M.IsCartesianProduct I Q κ κ)
    (agree : Dj_agree_d k ω κ Q A) (no : ¬ Im_measurable_d Z)
    (wk : M.mem ω κ) (wide : Lr_wide_d ω κ) {t : D.Domain}
    (next : D.IsHartogsNumber J t ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩) (wide' : Lr_wide_d ω t.val)
    (vu : M.MemberSubset V U) (known : ∀ x, M.mem x V → Dj_core_d k ω x) :
    Dj_cc_d ω κ V := by
  intro F fn
  have card := (h.regular_l Z hw sq agree).isCardinal
  obtain_dep ⟨T, size, cover⟩ := dj_core_family_l C hw no wk card next wide' fn
    (fun x hx => ⟨known x hx, ((u x).mp (vu x hx)).1⟩)
  balance [h.family_meet_l Z]

theorem Dj_break_d.iterable_l {a X : M.Domain} (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (u : Ed_filter_d I j κ κ U) (sq : M.IsCartesianProduct I Q κ κ)
    (agree : Dj_agree_d k ω κ Q A) (no : ¬ Im_measurable_d Z)
    (wk : M.mem ω κ) (wide : Lr_wide_d ω κ) {t : D.Domain}
    (next : D.IsHartogsNumber J t ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩) (wide' : Lr_wide_d ω t.val)
    (br : Dj_break_d k ω κ Q U a X V) : Dj_iterable_d k κ X V := by
  apply br.stage.countable_iterable_l C hw
  exact h.trace_cc_l C hw u sq agree no wk wide next wide' (fun x hx => (br.cut.1 x hx).2)
    (fun x hx => br.old x (br.cut.1 x hx).1 (.inl (br.stage.ultra.base.bounds x hx)))

end YesMetaZFC.SetTheory.InnerModel
