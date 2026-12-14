import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentCone
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # 最早下降界的极限性与在 K 中的共尾性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U α β Y f g P : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

open FilterZF

omit hw in
include Z in
theoremₛ Dj_down_d.limit_l (oa : M.IsOrdinal α)
    (base : Base_d κ U) (proper : Proper_d U) (down : Dj_down_d κ U α Y)
    (high : ∀ f, M.mem f Y → ∀ b, M.mem b α → ∀ P, M.mem P U →
      ¬ ∀ i, M.mem i P → ∃ y, M.mem y b ∧ Rd_entry_d i y f) : M.IsLimitOrdinal α := by
  obtain_dep ⟨f, fy, _⟩ := down.1
  obtain_dep ⟨fn, g, gy, T, tu, rel⟩ := down.2 f fy
  obtain_dep ⟨z, zk⟩ := proper κ base.top
  obtain_dep ⟨w, wa, _⟩ := fn.2.1 z zk
  refine ⟨oa, ⟨w, wa⟩, fun b ba => ?_⟩
  apply Classical.byContradiction
  intro none
  apply high g gy b ba T tu
  intro i it
  obtain_dep ⟨x, _, y, ya, ix, _, xy⟩ := rel i it
  refine ⟨x, ?_, ix⟩
  rcases oa.compare_eq_l Z.1 ya ba with eq | lt | gt
  · exact eq ▸ xy
  · exact (oa.mem ba).transitive y lt x xy
  · exact (none ⟨y, ya, gt⟩).elim

/-- 将 K 中给出的函数图重新读作 K 模型中的函数。 -/
theoremₛ dj_function_read_l {a b h} (fn : Fn0_d a.val b.val h.val) :
    D.IsSetFunctionFromTo J h a b := by
  let ρ : Env D 3 := ⟨Fin.cases a (Fin.cases b (fun _ => h)), fun _ => a⟩
  have im := dj_core_inner_l Z ω
  have abs := delta0_image_l Subtype.val im.inj im.full (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ
  exact fn0_function_l l ((fn0_sat_l W.1 ρ .newest (.bound 1) (.bound 2)).mp
    (abs.mpr ((fn0_sat_l Z.1 _ _ _ _).mpr fn)))

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ) (u : Ed_filter_d I j κ κ U)
  (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ : D.Domain)
include h u sq agree

private set_predicate Dj_cof_test_d / dj_cof_test_m (α f g i t) in M :=
  ⟪∃ x ∈ α, ∃ y ∈ α, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(t,y,g) ∧ x ∈ y⟫

/-- 短共尾列会使某个共尾段的原像被测度命中。只反射真值矩阵，无须选择函数。 -/
private theoremₛ dj_short_cofinal_l {a r c} (rk : M.mem r.val κ)
    (cf : D.IsCofinalOrdinalSequence J c r a)
    (kf : Dj_core_d k ω f) (fn : Fn0_d κ a.val f) :
    ∃ b P, M.mem b a.val ∧ M.mem P U ∧ ∀ i, M.mem i P → ∃ y, M.mem y b ∧ Rd_entry_d i y f := by
  have im := dj_core_inner_l Z ω
  have seq := KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full cf.isSetFunctionFromTo
  let ρ : Env M 3 := ⟨Fin.cases a.val (Fin.cases f (fun _ => c.val)), fun _ => f⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_cof_test_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  have sat i t : φ.denote ρ i t ↔ Dj_cof_test_d a.val f c.val i t := readₛ dj_cof_test_sat_l Z.1 ..
  obtain_dep ⟨R, cr, rel⟩ := Dj_core_d.relation_l Z hw v.property r.property φ ρ
    (Fin.cases a.property (Fin.cases kf (fun _ => c.property)))
  have sub : M.MemberSubset R Q := by
    intro p pr
    obtain_dep ⟨i, ik, t, tr, tag, _⟩ := (rel p).mp pr
    exact (sq p).mpr ⟨i, ik, t, h.limit.1.transitive r.val rk _ tr, tag⟩
  have rb := h.subLevel R (agree R cr (.inr sub))
  obtain_dep ⟨P, pu, tail⟩ := h.toDj_hull_map_d.tails_l Z hw u _ rk
  have all i (ip : M.mem i P) : ∃ t, M.mem t i ∧ Rd_entry_d i t R := by
    have ik := ((u P).mp pu).1 i ip
    obtain_dep ⟨x, xa, ix⟩ := fn.2.1 i ik
    obtain_dep ⟨S, ran, un⟩ := cf.isLimit.2.2
    obtain_dep ⟨y, ys, xy⟩ := (un ⟨x, a.property.transitive_l Z xa⟩).mp xa
    obtain_dep ⟨t, ty⟩ := (ran y).mp ys
    have tr := cf.isSetFunctionFromTo.input_mem_of_pairMember ty
    obtain_dep ⟨p, tag⟩ := I.total i t.val
    exact ⟨t.val, (h.limit.1.mem ik).transitive _ (tail i ip) _ tr, p, tag,
      (rel p).mpr ⟨i, ik, t.val, tr, tag, (sat i _).mpr ⟨x, xa, y.val,
        cf.isSetFunctionFromTo.output_mem_of_pairMember ty, ix, KP.kp_edge_image_l l k Subtype.val im.inj im.full ty, xy⟩⟩⟩
  obtain_dep ⟨t, W₀, _, wu, row⟩ := h.toDj_hull_map_d.regressive_l Z hw u pu rb all
  have get i (iw : M.mem i W₀) : Dj_cof_test_d a.val f c.val i t := by
    obtain_dep ⟨p, tag, pr⟩ := row i iw
    obtain_dep ⟨_, _, _, _, tag', test⟩ := (rel p).mp pr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact (sat i t).mp test
  obtain_dep ⟨U', eu, ultra⟩ := h.toDj_hull_map_d.measure_l Z hw
  obtain_dep ⟨i, iw⟩ := ultra.proper W₀ (ed_filter_unique_l I Z.1 u eu ▸ wu)
  obtain_dep ⟨_, _, b, ba, _, tb, _⟩ := get i iw
  refine ⟨b, W₀, ba, wu, fun m mw => ?_⟩
  obtain_dep ⟨x, _, y, _, mx, ty, xy⟩ := get m mw
  exact ⟨x, seq.1.2 t y b ty tb ▸ xy, mx⟩

/-- 最小下降界在 K 中的共尾度恰为临界点。 -/
theoremₛ Dj_descent_d.cofinality_l {a} (oa : M.IsOrdinal a.val)
    (desc : Dj_descent_d k ω κ U a.val) (min : ∀ b, M.mem b a.val → ¬ Dj_descent_d k ω κ U b) :
    D.IsCofinality J v a := by
  obtain_dep ⟨Y, down, core⟩ := desc
  obtain_dep ⟨V, eu, ultra⟩ := h.toDj_hull_map_d.measure_l Z hw
  have eq := ed_filter_unique_l I Z.1 eu u
  subst V
  have high f (fy : M.mem f Y) b (ba : M.mem b a.val) P (pu : M.mem P U) :=
    fun bound => min b ba (down.shrink_l Z hw h.limit.1 (oa.mem ba) ultra.base ultra.proper core fy pu bound)
  have lim := down.limit_l Z oa ultra.base ultra.proper high
  have im := dj_core_inner_l Z ω
  have la := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := a)).mpr lim
  obtain_dep ⟨r, cf⟩ := ZF.cofinality_exists_l J W la
  obtain_dep ⟨f, fy, _⟩ := down.1
  have fn := (down.2 f fy).1
  have oc := (h.regular_l Z hw sq agree).isCardinal.1
  rcases KP.ordinal_trichotomy_l l oc cf.1.1 with e | kr | rk
  · exact e.symm ▸ cf
  · let z : D.Domain := ⟨f, core f fy⟩
    have ff := dj_function_read_l Z hw (a := v) (b := a) (h := z) fn
    obtainₛ R, ran := ⟪ranₛ(z)⟫ via W, ff
    obtain_dep ⟨b, ba, bound⟩ := (cf.range_bounded_of_domain_mem W J kr ff ran).exists_bound
    obtain_dep ⟨c, ca, bc⟩ := la.2.2 b ba
    exfalso
    apply high f fy c.val ca κ ultra.base.top
    intro i ik
    let x : D.Domain := ⟨i, dj_core_ordinal_l Z i (h.limit.1.mem ik)⟩
    obtain_dep ⟨y, _, iy⟩ := ff.2.2 x ik
    have yc := (bound y ((ran y).mpr ⟨x, iy⟩)).elim (fun e => e.symm ▸ bc)
      ((la.1.mem ca).transitive b bc y)
    exact ⟨y.val, yc, KP.kp_edge_image_l l k Subtype.val im.inj im.full iy⟩
  · obtain_dep ⟨c, seq⟩ := cf.hasCofinalSequence
    obtain_dep ⟨b, P, ba, pu, bound⟩ := dj_short_cofinal_l Z hw h u sq agree rk seq (core f fy) fn
    exact (high f fy b ba P pu bound).elim

end YesMetaZFC.SetTheory.InnerModel
