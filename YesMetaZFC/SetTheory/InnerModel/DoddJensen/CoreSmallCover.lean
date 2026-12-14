import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 用 K 中的正则后继阻止小共尾族覆盖大集合
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ X A f : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

variable {d t P G : D.Domain} (card : D.IsCardinal J d) (wk : M.mem ω d.val)
  (next : D.IsHartogsNumber J t d)
include hw card wk next

/-- K 中一条从后继基数出发的单射，落入任何 K 小集的下标都有严格上界。 -/
private theoremₛ dj_indices_bound_l {T} (inj : D.IsSetInjectionFromTo J G t P)
    (small : Dj_small_d k ω d.val T) :
    ∃ v, M.mem v t.val ∧ ∀ i x, Rd_entry_d i x G.val → M.mem x T → M.mem i v := by
  have im := dj_core_inner_l Z ω
  let u : D.Domain := ⟨T, small.1⟩
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have ew := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun x => M.mem x d.val) ew) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next
  have modelZF : (D).Models ZF := W
  obtainₛ B, sep := ⟪i ∈ t | ∃ x ∈ u, rd_entry0_sat_l(i, x, G)⟫ via modelZF
  have sub : D.MemberSubset B t := fun i hi => ((sep i).mp hi).1
  obtainₛ r, res := ⟪G ↾ B⟫ using J via W
  have fn := res.isSetFunctionFromTo inj.1 sub
  have rb : D.IsSetInjectionFromTo J r B u := by
    refine ⟨⟨fn.1, fn.2.1, fun i hi => ?_⟩, fun i j x ix jx =>
      inj.2 i j x ((res.2 i x).mp ix).2 ((res.2 j x).mp jx).2⟩
    obtain_dep ⟨x, xu, ix⟩ := ((sep i).mp hi).2
    exact ⟨x, xu, (res.2 i x).mpr ⟨hi, ix⟩⟩
  obtain_dep ⟨_, g⟩ := dj_small_core_l Z hw (a := u) (d := d) small
  have dt := (next.2 d card.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
  have high := Fc_high_d.of_bound_l J reg.isLimitOrdinal
    (fun _ inc => ZF.small_subset_bounded_l J W reg inc dt)
  obtain_dep ⟨v, vt, bound⟩ := high B sub (ZF.exists_compositionInjection W J rb g)
  have out := KP.kp_function_from_to_image_l l k e im.inj im.full inj.1
  refine ⟨v.val, vt, ?_⟩
  intro i x ix xt
  let a : D.Domain := ⟨i, t.property.transitive_l Z (out.input_mem_of_pairMember ix)⟩
  let y : D.Domain := ⟨x, small.1.transitive_l Z xt⟩
  have edge : Rd_entry_d a y G ↔ Rd_entry_d i x G.val :=
    by balance [Model.Forcing.Internal.image_entry_iff_l (M := D) (N := M) e, im.inj, im.full, KP.exists_pair l, Z.1]
  exact bound a ((sep a).mpr ⟨inj.1.input_mem_of_pairMember (edge.mpr ix), ⟨y, xt, edge.mpr ix⟩⟩)

variable (ext : Extensional M) in
private set_predicate Dj_index_bound_d / dj_index_bound_m (f G x v) in M using ext :=
  ⟪∀ T, rd_entry0_sat_l(x,T,f) → ∀ i y, rd_entry0_sat_l(i,y,G) → y ∈ T → i ∈ v⟫

/-- 共尾族由 μ 个 K 小集组成。若后继的共尾度大于 μ，就连其并内的
任意 K 子集也不能达到这个后继基数。 -/
theoremₛ dj_core_cover_small_l (om : M.IsOrdinal μ) (high : Fc_high_d I μ t.val)
    (size : M.CardinalLessOrEqual I A μ) (fn : Fn0_d A X f) (cof : Ra_cofinal_d X f)
    (small : ∀ y, M.mem y X → Dj_small_d k ω d.val y) (sub : M.MemberSubset P.val X) :
    Dj_small_d k ω d.val P.val := by
  obtain_dep ⟨r, cr⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) P
  by_cases rt : D.mem r t
  · obtain_dep ⟨_, rd⟩ := (next.2 r cr.1.1).mp rt
    obtain_dep ⟨_, pr⟩ := cr.2.symm W J
    exact dj_core_small_l Z hw (a := P) (d := d) (ZF.exists_compositionInjection W J pr.1 rd)
  have tr : D.MemberSubset t r := by
    rcases KP.ordinal_trichotomy_l l next.1 cr.1.1 with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact cr.1.1.transitive t lt
    · exact (rt gt).elim
  obtainₛ _, inc := ⟪t ↪ r⟫ using J via W, tr
  obtain_dep ⟨_, rp⟩ := cr.2
  obtain_dep ⟨G, inj⟩ := ZF.exists_compositionInjection W J inc rp.1
  let φ : BinarySchema 2 := ⟨closedₛ dj_index_bound_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => G.val), fun _ => f⟩
  have read x v : φ.denote ρ x v ↔ Dj_index_bound_d f G.val x v := readₛ dj_index_bound_sat_l Z.1 ..
  obtain_dep ⟨g, fg, choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := A) (Y := t.val) (by
    intro x xa
    obtain_dep ⟨T, tx, xt⟩ := fn.2.1 x xa
    obtain_dep ⟨v, vt, bound⟩ := dj_indices_bound_l C hw card wk next inj (small T tx)
    exact ⟨v, vt, (read x v).mpr (fun S xs => (fn0_function_l k fn).1.2 x T S xt xs ▸ bound)⟩)
  obtainₛ B, ran := ⟪ranₛ(g)⟫
  have bt : M.MemberSubset B t.val := fun i hi =>
    ((ran i).mp hi).elim fun _ e' => fg.output_mem_of_pairMember e'
  obtain_dep ⟨b, bT, low⟩ := high B bt (ZF.range_size_l I Z om size fg ran)
  have im := dj_core_inner_l Z ω
  have fnG := KP.kp_function_from_to_image_l l k e im.inj im.full inj.1
  obtain_dep ⟨y, yp, by'⟩ := fnG.2.2 b bT
  obtain_dep ⟨x, T, xt, yt⟩ := cof y (sub y yp)
  obtain_dep ⟨v, _, xv⟩ := fg.2.2 x (fn.bound_l xt).1
  have bv := (read x v).mp (choose x v xv) T xt b y by' yt
  have ot := (KP.kp_ord_image_l l k e im.inj im.full).mp next.1
  exact (KP.mem_irrefl_d k b ((ot.mem bT).transitive v (low v ((ran v).mpr ⟨x, xv⟩)) b bv)).elim

end YesMetaZFC.SetTheory.InnerModel
