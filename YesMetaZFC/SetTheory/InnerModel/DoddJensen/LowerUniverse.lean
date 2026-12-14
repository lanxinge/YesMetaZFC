import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerCore
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs

/-! # 低部一旦包含全部 K 集合就等于 K
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


local_alias "e" => (Subtype.val : D.Domain → M.Domain)
variable (all : ∀ x, Dj_core_d k ω x → Dj_lower_d k x)
include hw all

/-- 用 K 中的单射给一个低部集合编号。像只用差、积和值域构造，故仍在低部。
序数子集已有生成鼠模型见证，于是可在 K 中取回原集。 -/
private theoremₛ dj_lower_subset_l {B x} (cb : Dj_core_d k ω B)
    (xb : M.MemberSubset x B) (low : Dj_lower_d k x) : Dj_core_d k ω x := by
  let z : D.Domain := ⟨B, cb⟩
  obtain_dep ⟨γ, card, _, h⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) z
  obtain_dep ⟨f, bij, _⟩ := ZF.exists_inverseBijectionWithPairs W J h
  have im := dj_core_inner_l Z ω
  have og := (KP.kp_ord_image_l l k e im.inj im.full).mp card.1
  have out := KP.kp_bijection_image_l l k e im.inj im.full bij
  have lf := all _ f.property
  obtainₛ P, prod := ⟪x ×ₖ γ.val⟫
  have lp := dj_lower_closed_l Z .prod low (dj_lower_ordinal_l Z og) low (x := P) (fun p => (prod p).trans
    ⟨fun ⟨a, ax, b, bg, tag⟩ => ⟨a, b, ax, bg, tag⟩, fun ⟨a, b, ax, bg, tag⟩ => ⟨a, ax, b, bg, tag⟩⟩)
  obtain_dep ⟨Q, diff⟩ := KP.difference_exists_d k P f.val
  have lq := dj_lower_closed_l Z .diff lf lp lf diff
  obtain_dep ⟨R, cut⟩ := KP.difference_exists_d k Q f.val
  have lr := dj_lower_closed_l Z .diff lf lq lf cut
  have edge a b : Rd_entry_d a b R ↔ M.mem a x ∧ Rd_entry_d a b f.val := by
    constructor
    · rintro ⟨p, tag, pr⟩
      obtain ⟨pf, nq⟩ := (cut p).mp pr
      have pp : M.mem p P := Classical.byContradiction fun no => nq ((diff p).mpr ⟨pf, no⟩)
      obtain_dep ⟨_, ax, _, _, tag'⟩ := (prod p).mp pp
      exact ⟨(kpair_injective_l M tag' tag).1 ▸ ax, p, tag, pf⟩
    · rintro ⟨ax, h⟩
      have bg := out.1.1.output_mem_of_pairMember h
      obtain_dep ⟨p, tag, pf⟩ := h
      exact ⟨p, tag, (cut p).mpr ⟨pf, fun pq => ((diff p).mp pq).2 ((prod p).mpr ⟨a, ax, b, bg, tag⟩)⟩⟩
  obtain_dep ⟨A, ran⟩ := rd_fun_exists_l k .range R R R
  have ag : M.MemberSubset A γ.val := by
    intro b ba
    obtain_dep ⟨a, ab⟩ := (ran b).mp ba
    exact out.1.1.output_mem_of_pairMember ((edge a b).mp ab).2
  have ca := dj_core_of_single_l Z (dj_lower_ordinal_subset_construct_l Z hw og ag
    (dj_lower_closed_l Z .range lr lr lr ran))
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => f.val), fun _ => B⟩
  have read a : φ.denote ρ a ↔ ∃ b, M.mem b A ∧ Rd_entry_d a b f.val := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]; rfl
  obtain_dep ⟨T, ct, sep⟩ := cb.sep_l Z hw φ ρ (Fin.cases ca (fun _ => f.property))
  suffices T = x from this ▸ ct
  apply Z.1.eq_of_same_members
  intro a
  refine (sep a).trans ⟨fun h => ?_, fun ax => ⟨xb a ax, ?_⟩⟩
  · obtain_dep ⟨b, ba, ab⟩ := (read a).mp h.2
    obtain_dep ⟨c, cb'⟩ := (ran b).mp ba
    obtain ⟨cx, cb''⟩ := (edge c b).mp cb'
    exact out.1.2 c a b cb'' ab ▸ cx
  · obtain_dep ⟨b, _, ab⟩ := out.1.1.2.2 a (xb a ax)
    exact (read a).mpr ⟨b, (ran b).mpr ⟨a, (edge a b).mpr ⟨ax, ab⟩⟩, ab⟩

variable (p : M.Models KP) in
private set_predicate Dj_low_core_d / dj_low_core_m (ω x) in M using p :=
  ⟪Dj_lower_d(x) → Dj_core_d(ω,x)⟫

theoremₛ dj_lower_eq_l (x : M.Domain) : Dj_lower_d k x ↔ Dj_core_d k ω x := by
  let φ : UnarySchema 1 := ⟨closedₛ dj_low_core_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have read y : φ.denote ρ y ↔ Dj_low_core_d k ω y := readₛ dj_low_core_sat_l k ..
  refine ⟨(read x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x), all x⟩
  intro y ih
  apply (read y).mpr
  intro hy
  obtain_dep ⟨_, T, rank, yt⟩ := ZF.v_cover_l I Z y
  obtain_dep ⟨B, cb, part⟩ := dj_core_rank_l Z hw rank
  exact dj_lower_subset_l C hw all cb
    (fun z zy => (part z).mpr ⟨v_transitive_l I rank y yt z zy, (read z).mp (ih z zy) (hy.transitive_l Z zy)⟩) hy

end YesMetaZFC.SetTheory.InnerModel
