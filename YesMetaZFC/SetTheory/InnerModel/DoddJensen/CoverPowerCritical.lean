import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerLocal

/-! # 不依赖类良基性的局部临界点与因子分解
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F R V : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η, dj_core_ordinal_l Z η g.height⟩ : K.Domain)
open FilterZF

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A) (wk : M.mem ω κ)
  (pow : Dj_power_d k ω κ R) (ultra : Rel_ultra_d κ R V) (cut : Ra_cut_d U R V)
include hw od ot g agree wk pow ultra cut

/-- 无论更高层是否良基，H(η) 的超幂都能通过原图在 κ 处的求值坍塌。 -/
theoremₛ factor_l :
    ∃ Y i G q p, Dj_up_d k ω κ E V Y i ∧ Dj_rows_d k ω κ E V Y i G q ∧
      M.MemberSubset G E ∧ Dj_seed_factor_d κ j q Y F p ∧
      (∀ x y z, Rd_entry_d x y i → Rd_entry_d x z j → Rd_entry_d y z p) ∧
      (∀ x, M.mem x κ → Rd_entry_d x x i ∧ Rd_entry_d x x p) ∧ Rd_entry_d κ κ p ∧
      M.CardinalLessOrEqual I Y μ := by
  obtain ⟨next, _, hh, _⟩ := g.full_l C hw od ot agree
  obtainₛ o, wo := ⟪ωₛ[K]⟫ via W
  have im := dj_core_inner_l Z ω
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have ov : K.mem o v := Eq.mpr (congrArg (fun z => M.mem z κ) eq) wk
  have cv := (g.toDj_lift_d.regular_l Z hw g.square agree).isCardinal
  have inf : K.IsInfiniteCardinal J o v := ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive o ov)⟩
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next
  have wt := g.height.transitive κ g.above ω wk
  have small {G} (sp : ∀ f, M.mem f G ↔ Dj_core_d k ω f ∧ Fn0_d κ E f) : M.MemberSubset G E :=
    fun f fg => ((dj_power_source_l C hw reg wt hh (v := v) g.critical pow sp).2 f |>.mp fg).1
  have eb : M.MemberSubset E B := fun f fe => g.subLevel f (g.subPart f fe)
  have m := g.toLr_map_d
  obtain_dep ⟨Y, i, up⟩ := dj_power_collapse_l C hw reg wt hh (v := v) g.critical pow ultra (by
    intro b T c G q H L src ul
    exact ul.local_wf_l Z hw m g.move g.upper g.filter g.part (fun x xv => (cut.1 x xv).2)
      src (fun f fg => eb f (small ul.1 f fg)))
  obtain_dep ⟨G, q, r⟩ := up.rows_l Z ultra.base
  have ge := small r.space
  have gb : M.MemberSubset G B := fun f fg => eb f (ge f fg)
  obtain_dep ⟨p, s⟩ := r.factor_l Z hw m g.move g.upper g.filter pow ultra cut v.property g.smallPart g.part gb
  have comp x y z (xy : Rd_entry_d x y i) (xz : Rd_entry_d x z j) :=
    s.constant_l Z hw m g.move g.upper r gb xy xz
  have ke := g.sourceTrans κ g.critical
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := up.elementary
  have low x (xk : M.mem x κ) : ∃ y, Rd_entry_d x y i ∧ Rd_entry_d y x p := by
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (ke x xk)
    exact ⟨y, xy, comp x y x xy (g.fixed x xk)⟩
  obtain_dep ⟨z, zk⟩ := s.seed_l Z hw m g.move g.upper r gb g.limit.1 ke
  obtain ⟨eqz, fix⟩ := s.fixed_l Z up.trans g.limit.1.transitive
    (fun x xk => (low x xk).imp fun _ h => h.2) zk
  refine ⟨Y, i, G, q, p, up, r, ge, s, comp, ?_, eqz ▸ zk, ?_⟩
  · intro x xk
    obtain_dep ⟨y, xy, yx⟩ := low x xk
    exact ⟨s.inject yx (fix x xk) ▸ xy, fix x xk⟩
  obtain_dep ⟨_, yg⟩ := ZFC.surjection_bound_l I C (fn0_function_l k r.values)
    (fun y yy => (r.onto y yy).imp fun _ fy => ⟨(r.values.bound_l fy).1, fy⟩)
  obtainₛ _, inj := ⟪G ↪ B⟫ using I via gb
  obtain_dep ⟨_, yb⟩ := ZF.exists_compositionInjection Z I yg inj
  obtain_dep ⟨_, bm⟩ := g.size
  exact ZF.exists_compositionInjection Z I yb bm

/-- 局部常值嵌入确实移动 κ，且在 K 的幂集上导出最初的超滤。 -/
theoremₛ local_critical_l (hd : M.IsHartogsNumber I δ μ) :
    ∃ Y i b, Dj_up_d k ω κ E V Y i ∧ M.CardinalLessOrEqual I Y μ ∧ M.IsOrdinal b ∧
      M.mem κ b ∧ M.mem b δ ∧ Rd_entry_d κ b i ∧
      (∀ x, M.mem x κ → Rd_entry_d x x i) ∧ Ed_trace_d I i κ R V := by
  obtain_dep ⟨Y, i, G, q, p, up, _, _, s, comp, fix, kk, size⟩ :=
    g.factor_l C hw od ot agree wk pow ultra cut
  obtain_dep ⟨_, _, _, _, src, dst, map⟩ := up.elementary
  obtain_dep ⟨b, by', kb⟩ := map.1.1.2.2 κ g.critical
  have ob := map.ordinal_l Z hw g.sourceTrans up.trans src dst kb g.limit.1
  have lt := (s.member kk (comp κ b δ kb g.move)).mpr g.upper
  obtainₛ _, inj := ⟪b ↪ Y⟫ using I via (up.trans b by')
  obtain_dep ⟨r, ym⟩ := size
  have bd := (hd.2 b ob).mpr (ZF.exists_compositionInjection Z I inj ym)
  refine ⟨Y, i, b, up, ⟨r, ym⟩, ob, lt, bd, kb, fun x xk => (fix x xk).1, ?_⟩
  obtain ⟨_, _, hh, _⟩ := g.full_l C hw od ot agree
  have lim := (KP.kp_limit_image_l l k Subtype.val (dj_core_inner_l Z ω).inj
    (dj_core_inner_l Z ω).full (a := a)).mpr ((g.toLr_map_d.limit_l Z hw g.image).mpr
      (by obtain_dep ⟨_, _, _, _, lim, _⟩ := g.slice; exact lim))
  intro x
  constructor
  · intro xv
    obtain ⟨xr, xu⟩ := cut.1 x xv
    obtain ⟨xk, cx⟩ := (pow x).mp xr
    have xe : M.mem x E := ZF.h_subsets_l J W lim hh (B := v) g.critical ⟨x, cx⟩ (fun y hy => xk y.val hy)
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x xe
    obtain_dep ⟨_, z, xz, kz⟩ := (g.filter x).mp xu
    exact ⟨xr, y, xy, (s.member kk (comp x y z xy xz)).mpr kz⟩
  · rintro ⟨xr, y, xy, ky⟩
    have xe := map.1.1.input_mem_of_pairMember xy
    obtain_dep ⟨z, xz⟩ := g.toLr_map_d.value_l (g.subLevel x (g.subPart x xe))
    exact cut.2 x xr ((g.filter x).mpr ⟨((pow x).mp xr).1, z, xz, (s.member kk (comp x y z xy xz)).mp ky⟩)

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
