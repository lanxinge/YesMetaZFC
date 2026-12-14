import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreLocalStructure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstImage

/-! # 共同可迭代层中的缺口给出精确的后继生成界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S P Q U Y : M.Domain} {Φ : List Lr_formula}
   (C : M.Models ZFC)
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

/-- 若共同层容纳这个遗传片段，低部见到的正则性在该界内就是 K 的正则性。 -/
theoremₛ Dj_local_stage_d.regular_l {d b} (wd : M.mem ω d.val) (cd : D.IsCardinal J d)
    (stage : Dj_local_stage_d k ω d.val Y U) (bd : D.mem b d)
    (reg : Dj_lower_regular_d k b.val) : D.IsRegularCardinal J b := by
  rcases reg.alternative_l C hw (b := b) with r | ⟨i, f, ib, cf, out, fn, un⟩
  · exact r
  have red : Dj_reduce_card_d k b.val i f := .inr ⟨fn, un⟩
  obtainₛ Q, sq := ⟪b.val ×ₖ b.val⟫
  have hx := dj_bounded_hered_l C hw wd cd bd sq cf (.inr (red.graph_l Z reg.1.1 ib sq))
  exact (out (stage.lower_l Z hw cd hx)).elim

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include h

theoremₛ Dj_lift_d.pool_l {t} (wt : M.mem ω τ) (eq : t.val = τ) (ct : D.IsCardinal J t)
    (basis : Dj_basis_d k ω τ P) (sp : Rd_entry_d S P j) : M.MemberSubset S A := by
  subst τ
  have m := h.toLr_map_d
  obtain_dep ⟨R, T, ar, rank, _, _, read⟩ := h.slice
  intro s ss
  obtain_dep ⟨y, sy⟩ := m.value_l (m.trans S (m.src_l sp) s ss)
  have small := (basis y).mp ((m.mem_l Z hw sy sp).mp ss)
  have yt := (small.hered_l C hw wt ct).rank_l Z hw ct rank
  exact (m.mem_l Z hw sy ar).mpr ((read y yt).mpr (dj_mouse_core_l (Z := Z) small.mouse_l))

/-- 从漏掉的子集或关系直接在共同层中取壳。原像中的每个鼠模型都在 A，
所以新取的鼠模型不可能在原像的初段里。 -/
theoremₛ Dj_lift_d.short_gap_l {v d} {r w}
    (wd cd) (vd : D.mem v d)
    (stage) (next : M.SuccessorOf r v.val) (step : M.SuccessorOf w r)
    (sq : M.IsCartesianProduct I Q v.val v.val) (miss : Dj_missing_d k ω v.val Q A)
    (sa : M.MemberSubset S A) : ∃ s, Dj_short_d k ω w s ∧ ¬ M.mem s S := by
  obtain_dep ⟨x, cx, loc, out⟩ := miss
  have xy := stage.2.2.2 x (dj_bounded_hered_l C hw wd cd vd sq cx loc)
  have it := stage.2.2.1
  obtain_dep ⟨E, X, V, m, _, xx, ρ, p, suc, gen⟩ := loc.elim
    (it.ordinal_subset_mouse_l Z hw vd xy) (fun sub => it.relation_gen_l Z hw vd sq sub xy)
  have eq := Z.1.eq_of_same_members ρ r fun i => (suc i).trans (next i).symm
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k E X V
  refine ⟨s, ⟨E, X, V, v.val, ρ, p, code, m, eq.symm ▸ step.predecessor_mem, suc, gen⟩, fun ss => ?_⟩
  exact out (h.transLevel X (rd_triple_mem_l code h.transLevel (sa s ss)).2.1 x xx)

open Ideal

/-- 在 v 以上的第一处遗漏。临界点不低于 κ，并且恰可用 v+1 和有限参数生成。 -/
def Dj_tight_d (p : M.Models KP) (ω v κ η d j S : M.Domain) : Prop :=
  ∃ r w s E X V q, M.SuccessorOf r v ∧ M.SuccessorOf w r ∧ M.mem w η ∧
    Dj_first_d p ω w S s ∧ Dj_hered_d p ω d s ∧ Rd_triple_d s E X V ∧
    Dj_mouse1_d p ω E X V ∧ Dj_gen1_d p ω E X V r q ∧
    (∀ ρ b, Dj_gen1_d p ω E X V ρ b → M.MemberSubset v ρ) ∧
    M.mem v E ∧ M.MemberSubset κ E ∧ M.mem E d ∧
    (M.mem E η → ∃ β, Rd_entry_d E β j ∧ Dj_lower_regular_d p β)

theoremₛ Dj_lift_d.tight_l {v d u}
    (hd : M.IsHartogsNumber I δ μ) (ut : u.val = τ) (ct : D.IsCardinal J u) (wv : M.mem ω v.val)
    (cv : D.IsCardinal J v) (nd : D.IsHartogsNumber J d v) (ve : M.mem v.val η)
    (fix : Dj_fixed_d k ω v.val j A) (stage : Dj_local_stage_d k ω δ Y U)
    (basis sp) (span : Dj_span_d k ω η S j)
    (mem : (⟨2, dj_compress_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (sq miss) :
    Dj_tight_d k ω v.val κ η d.val j S := by
  have g := h.toLr_map_d
  have im := dj_core_inner_l Z ω
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have ov : D.mem o v := Eq.mpr (congrArg (fun z => M.mem z v.val) eq) wv
  have inf : D.IsInfiniteCardinal J o v := ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive o ov)⟩
  have ld := (KP.kp_limit_image_l l k Subtype.val im.inj im.full).mp
    (ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf nd).isLimitOrdinal
  have vd' := (nd.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
  let t : D.Domain := ⟨δ, dj_core_ordinal_l Z δ hd.1⟩
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := t) (hd.isCardinal Z I)
  have vd := hd.1.transitive η (h.below_l Z hd) v.val ve
  have wd := hd.1.transitive _ vd ω wv
  obtain_dep ⟨_, _, _, _, lim, dt, _⟩ := h.slice
  have le := (g.limit_l Z hw h.image).mpr lim
  have vt := lim.1.transitive δ dt v.val vd
  obtain_dep ⟨r, or', next⟩ := KP.ordinal_successor_l k (le.1.mem ve)
  obtain_dep ⟨w, ow, step⟩ := KP.ordinal_successor_l k or'
  have we := oc_succ_in_lim_l k le (oc_succ_in_lim_l k le ve next) step
  have sa := h.pool_l C hw (lim.1.transitive _ vt _ wv) ut ct basis sp
  have gap := h.short_gap_l C hw wd cd (v := v) vd stage next step sq miss sa
  obtain_dep ⟨s, first⟩ := span.front.first_l C hw ow (le.1.transitive w we) gap
  obtain_dep ⟨low, E, X, V, tag, m, ve', lt, high⟩ := h.first_bounds_l C hw wv vt cv nd fix basis sp
    (ld.1.transitive w (oc_succ_in_lim_l k ld (oc_succ_in_lim_l k ld vd' next) step)) first
  have st := m.2.1.stage_l Z
  have regular (ee : M.mem E η) : ∃ β, Rd_entry_d E β j ∧ Dj_lower_regular_d k β := by
    obtain_dep ⟨β, eb⟩ := g.value_l (g.trans η (g.src_l h.image) E ee)
    exact ⟨β, eb, first.lower_regular_l Z hw g mem lim basis ((g.mem_l Z hw eb h.image).mp ee) sp eb tag m⟩
  have ke : M.MemberSubset κ E := by
    rcases KP.ordinal_trichotomy_l k h.limit.1 st.ordinal with eq | hk | ek
    · exact eq ▸ fun _ p => p
    · exact st.ordinal.transitive _ hk
    obtain_dep ⟨β, eb, reg⟩ := regular (le.1.transitive κ h.above E ek)
    have eq := g.unique_l eb (h.fixed E ek)
    subst β
    let b : D.Domain := ⟨E, dj_core_ordinal_l Z E st.ordinal⟩
    have rb := stage.regular_l C hw wd cd (b := b) (hd.1.transitive κ h.upper E ek) reg
    exact (ZF.cardinal_not_le_member_l J W (μ := v) rb.isCardinal ve' ((nd.2 b rb.isCardinal.1).mp lt)).elim
  obtain_dep ⟨_, _, _, _, ρ, q, code, _, rw', _, gen⟩ := first.1
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tag code
  have sub : M.MemberSubset ρ r := ((step ρ).mp rw').elim (or'.transitive ρ)
    (fun same i hi => (same i).mp hi)
  exact ⟨r, w, s, E, X, V, q, next, step, we, first, low, tag, m,
    gen.enlarge_l K st sub (oc_succ_in_lim_l k st.limit_l ve' next), high, ve', ke, lt, regular⟩

end YesMetaZFC.SetTheory.InnerModel
