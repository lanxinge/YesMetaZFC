import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBoundaries

/-! # 核心模型关系的读回与首个遗漏的鼠模型

只要 K 内部凝聚给出的两个序数还小于 η，且所需的鼠模型没有遗漏，
相应的关系便已在原像的 K 秩段里。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S Q : M.Domain} {Φ : List Lr_formula}
section
variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw h

variable (e : Extensional M) in
private set_predicate Dj_low_code_d / dj_low_code_m (α x) in M using e :=
  ⟪x ⊆ α ∨ ∀ p ∈ x, ∃ i ∈ α, ∃ t ∈ α, kpair0_sat_l(p,i,t)⟫

omit h hw in
private theoremₛ dj_low_code_l {α x Q} (sq : M.IsCartesianProduct I Q α α) :
    Dj_low_code_d α x ↔ M.MemberSubset x α ∨ M.MemberSubset x Q :=
  or_congr Iff.rfl ⟨fun rel p hp => (sq p).mpr (rel p hp), fun sub p hp => (sq p).mp (sub p hp)⟩

theoremₛ Dj_lift_d.low_code_l {α x y} (ae : M.mem α η)
    (sq) (loc : M.MemberSubset x α ∨ M.MemberSubset x Q)
    (xy : Rd_entry_d x y j) (cy : Dj_core_d k ω y) : M.mem x A := by
  have m := h.toLr_map_d
  obtain_dep ⟨β, ab⟩ := m.value_l (m.trans η (m.src_l h.image) α ae)
  obtain_dep ⟨G, V, ag, rank, lim, _, read⟩ := h.slice
  obtainₛ P, prod := ⟪β ×ₖ β⟫
  let φ := dj_low_code_m (.newest : Term 2) (.bound 1)
  let ρ (i x : M.Domain) : Env M 2 := ⟨Fin.cases i (fun _ => x), fun _ => x⟩
  have sat i x : Formula.satisfies (ρ i x) φ ↔ Dj_low_code_d i x := dj_low_code_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
    (ρ α x) (ρ β y) (Fin.cases ab (fun _ => xy))
  have low := (dj_low_code_l Z prod).mp ((sat β y).mp
    (eq.mp ((sat α x).mpr ((dj_low_code_l Z sq).mpr loc))))
  have bv := ZF.v_ordinal_mem_l I Z rank ((m.mem_l Z hw ab h.image).mp ae)
  have pv := ZF.v_product_mem_l I Z rank lim bv bv prod
  have yv := low.elim (v_subset_mem_l I rank bv) (v_subset_mem_l I rank pv)
  exact (m.mem_l Z hw xy ag).mpr ((read y yv).mpr cy)

/-- 在给定生成界 d 下，t 是第一个没有进入 S 的鼠模型。 -/
def Dj_first_d (p : M.Models KP) (ω d S t : M.Domain) : Prop :=
  Dj_short_d p ω d t ∧ ¬ M.mem t S ∧
    (∀ s, M.mem s S → Dj_mouse_lt_d p ω s t) ∧
    ∀ s, Dj_short_d p ω d s → Dj_mouse_lt_d p ω s t → M.mem s S

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_front_d.first_l {d} (f : Dj_front_d k ω η S) (od : M.IsOrdinal d)
    (de : M.MemberSubset d η) (miss : ∃ s, Dj_short_d k ω d s ∧ ¬ M.mem s S) :
    ∃ t, Dj_first_d k ω d S t := by
  obtain_dep ⟨U, basis⟩ := dj_basis_exists_l C hw od
  obtainₛ E, diff := ⟪z ∈ U | z ∉ S⟫
  obtain_dep ⟨u, hu, nu⟩ := miss
  obtain_dep ⟨R, wo, rel⟩ := dj_mouse_wellorder_l C hw (fun s hs => ((basis s).mp hs).mouse_l)
  obtain_dep ⟨t, te, min⟩ := wo.least E (fun s hs => ((diff s).mp hs).1)
    ⟨u, (diff u).mpr ⟨(basis u).mpr hu, nu⟩⟩
  obtain ⟨tu, nt⟩ := (diff t).mp te
  have ht := (basis t).mp tu
  refine ⟨t, ht, nt, ?_, ?_⟩
  · intro s ss
    rcases dj_mouse_compare_l C hw (f s ss).1.mouse_l ht.mouse_l with eq | lt | gt
    · exact (nt (eq ▸ ss)).elim
    · exact lt
    · exact (nt ((f s ss).2 t (ht.mono_l de) gt)).elim
  · intro s hs lt
    apply Classical.byContradiction
    intro ns
    rcases min s ((diff s).mpr ⟨(basis s).mpr hs, ns⟩) with same | gt
    · obtain rfl := Z.1.eq_of_same_members t s same
      exact lt.asymm_l Z lt
    · exact lt.asymm_l Z ((rel t s).mp gt).2.2

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include h in
theoremₛ Dj_lift_d.first_l {v d} (span : Dj_span_d k ω η S j)
    (wv : M.mem ω v.val) (cv : D.IsCardinal J v) (next : D.IsHartogsNumber J d v)
    (de : M.MemberSubset d.val η) (sq : M.IsCartesianProduct I Q v.val v.val)
    (miss : Dj_missing_d k ω v.val Q A) : ∃ t, Dj_first_d k ω d.val S t := by
  have od : M.IsOrdinal d.val := (KP.kp_ord_image_l l k Subtype.val
    (dj_core_inner_l Z ω).inj (dj_core_full_l Z)).mp next.1
  apply span.front.first_l C hw od de
  obtain_dep ⟨x, cx, loc, out⟩ := miss
  have vd := (next.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ g => g))
  have hx := dj_bounded_hered_l C hw (od.transitive _ vd _ wv) (next.isCardinal W J) vd sq cx loc
  obtain_dep ⟨r, E, T, a, Y, rd, _, _, f, tc, ad, ly, xy, _⟩ := hx.condense_l C hw wv cv next
  apply Classical.byContradiction
  intro none
  have sub : M.MemberSubset E S := fun s hs => Classical.byContradiction fun ns =>
    none ⟨s, (f s hs).1.mono_l (od.transitive r rd), ns⟩
  obtain_dep ⟨P, yp, cp⟩ := span.layers (de r rd) (de a ad) f sub tc ly
  have m := h.toLr_map_d
  obtain_dep ⟨y, mv⟩ := m.value_l (m.trans Y (m.src_l yp) x xy)
  exact out (h.low_code_l Z hw (de v.val vd) sq loc mv (cp.transitive_l Z ((m.mem_l Z hw mv yp).mp xy)))

end YesMetaZFC.SetTheory.InnerModel
