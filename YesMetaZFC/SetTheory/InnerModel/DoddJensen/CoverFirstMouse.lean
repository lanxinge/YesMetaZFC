import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpan

/-! # 首个遗漏鼠模型的生成界、临界点与比较高度
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S P t : M.Domain} {Φ : List Lr_formula}
open Ideal

theoremₛ Dj_first_d.strict_l {l} {d θ F s x y a ρ p b σ q}
    (span : Dj_span_d l ω η S j) (de : M.MemberSubset d η) (first : Dj_first_d l ω d S t)
    (ss : M.mem s S) (sk : Dj_mouse_key_d l ω θ F s x) (tk : Dj_mouse_key_d l ω θ F t y)
    (sx : Rd_triple_d x a ρ p) (ty : Rd_triple_d y b σ q) : M.mem a b := by
  have oa := sk.tuple_l
  obtain_dep ⟨_, _, _, code, ord, _⟩ := oa
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l sx code
  obtain_dep ⟨_, _, _, code, ord', _⟩ := tk.tuple_l
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l ty code
  have no (le : M.MemberSubset b a) := first.2.1 (span.closed ss (first.1.mono_l de)
    ⟨θ, F, y, x, b, σ, q, a, ρ, p, tk, sk, ty, sx, le⟩)
  rcases KP.ordinal_trichotomy_l l ord ord' with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (ord.transitive _ gt)).elim

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_hered_d.ordinal_l {d v} {α}
    (next : D.IsHartogsNumber J d v) (small : Dj_hered_d k ω d.val t)
    (seen : ∀ T, M.TransitiveSet T → M.mem t T → M.mem α T) (oa : M.IsOrdinal α) :
    M.mem α d.val := by
  obtain_dep ⟨T, i, id', tr, tt, ct⟩ := small
  let B : D.Domain := ⟨T, ct.1⟩
  let b : D.Domain := ⟨i, d.property.transitive_l Z id'⟩
  let a : D.Domain := ⟨α, dj_core_ordinal_l Z α oa⟩
  have im := dj_core_inner_l Z ω
  have oa' := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := a)).mpr oa
  obtainₛ _, f := ⟪a ↪ B⟫ using J via W, (fun x hx => tr α (seen T tr tt) x.val hx)
  obtain_dep ⟨_, g⟩ := dj_small_core_l Z hw (a := B) (d := b) ct
  obtain_dep ⟨_, q⟩ := (next.2 b (next.1.mem id')).mp id'
  obtain_dep ⟨_, fg⟩ := ZF.exists_compositionInjection W J f g
  exact (next.2 a oa').mpr (ZF.exists_compositionInjection W J fg q)

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
variable {v : D.Domain}
include h

theoremₛ Dj_lift_d.fixed_mice_l (wv : M.mem ω v.val) (vt : M.mem v.val τ) (cv : D.IsCardinal J v)
    (fix : Dj_fixed_d k ω v.val j A) (basis : Dj_basis_d k ω τ P) (sp : Rd_entry_d S P j)
    (m : Dj_short_d k ω v.val t) : M.mem t S := by
  have tt := (fix t (m.hered_l C hw wv cv)).2
  obtain_dep ⟨_, _, _, _, lim, _, _⟩ := h.slice
  exact (h.toLr_map_d.mem_l Z hw tt sp).mpr ((basis t).mpr (m.mono_l (lim.1.transitive _ vt)))

theoremₛ Dj_lift_d.first_bounds_l .. {w} (wv vt cv next fix basis sp)
    (wd : M.MemberSubset w d.val) (first : Dj_first_d k ω w S t) :
    Dj_hered_d k ω d.val t ∧
      ∃ D₀ X V, Rd_triple_d t D₀ X V ∧ Dj_mouse1_d k ω D₀ X V ∧ M.mem v.val D₀ ∧ M.mem D₀ d.val ∧
        ∀ ρ p, Dj_gen1_d k ω D₀ X V ρ p → M.MemberSubset v.val ρ := by
  have vd := (next.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have im := dj_core_inner_l Z ω
  have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp next.1
  have low := (first.1.mono_l wd).hered_l C hw (od.transitive _ vd ω wv) (next.isCardinal W J)
  obtain_dep ⟨D₀, X, V, tag, m⟩ := first.1.mouse_l
  have st := m.2.1.stage_l Z
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have ov : D.mem o v := Eq.mpr (congrArg (fun z => M.mem z v.val) eq) wv
  have lim := (KP.kp_limit_image_l l k Subtype.val im.inj im.full).mp
    (ZF.infiniteCardinal_isLimitOrdinal W J ho (ZF.omega_cardinal_l J W ho)
      (show D.IsInfiniteCardinal J o v from ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive _ ov)⟩))
  have high ρ p (g : Dj_gen1_d k ω D₀ X V ρ p) : M.MemberSubset v.val ρ := by
    have or' := st.ordinal.mem g.1
    rcases KP.ordinal_trichotomy_l k lim.1 or' with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact or'.transitive _ lt
    obtain_dep ⟨σ, _, step⟩ := KP.ordinal_successor_l k or'
    have gen := g.enlarge_l K st (fun i hi => (step i).mpr (.inl hi)) (oc_succ_in_lim_l k st.limit_l g.1 step)
    exact (first.2.1 (h.fixed_mice_l C hw wv vt cv fix basis sp
      ⟨D₀, X, V, ρ, σ, p, tag, m, oc_succ_in_lim_l k lim gt step, step, gen⟩)).elim
  obtain_dep ⟨ρ, p, gen⟩ := m.2.2.2
  exact ⟨low, D₀, X, V, tag, m, ordinal_down_l k lim.1 st.ordinal (high ρ p gen) gen.1,
    low.ordinal_l C hw next (fun _ tr ht => (rd_triple_mem_l tag tr ht).1) st.ordinal, high⟩

omit hw h in
theoremₛ Dj_lift_d.restrict_l {N : Structure.{u}} {k : N.Models KP} {ω μ δ κ τ η B j A : N.Domain}
    {Ψ Φ : List Lr_formula} (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (sub : ∀ p, p ∈ Ψ → p ∈ Φ) : Dj_lift_d k ω μ δ κ τ η B j A Ψ :=
  { g with toDj_hull_map_d := { g.toDj_hull_map_d with toLr_map_d := g.toLr_map_d.small_l sub } }

end YesMetaZFC.SetTheory.InnerModel
