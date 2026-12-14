import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseInjections

/-! # 首个遗漏模型与低部的正则性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S P t : M.Domain} {Φ : List Lr_formula}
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

/-- K 若在 β 处有短共尾映射，该图不属于低部。若 β 在 K 中也正则，
最小反例的先前覆盖保证它的原像没有可数共尾序列。 -/
theoremₛ Dj_lower_regular_d.alternative_l {b} (reg : Dj_lower_regular_d k b.val) :
    D.IsRegularCardinal J b ∨
      ∃ i f, M.mem i b.val ∧ Dj_core_d k ω f ∧ ¬ Dj_lower_d k f ∧ Fn0_d i b.val f ∧ Dj_unbound_d i b.val f := by
  by_cases r : D.IsRegularCardinal J b
  · exact .inl r
  refine .inr ?_
  apply Classical.byContradiction
  intro no
  apply r
  apply Dj_lift_d.core_regular_l Z hw reg.1
  intro a f ab cf fn un
  have g := fn0_of_function_l k fn
  exact no ⟨a, f, ab, cf, fun lf => reg.2 a ab f lf (.inr ⟨g, un⟩), g, un⟩

/-- 位于 δ 和它在 K 中的后继之间时，可以直接指定一张跨越低部的单射。 -/
theoremₛ Dj_lower_regular_d.inject_l {b d c} (reg)
    (db : D.mem d b) (bc : D.mem b c) (next : D.IsHartogsNumber J c d) :
    ∃ f, Dj_core_d k ω f ∧ ¬ Dj_lower_d k f ∧ M.IsSetInjectionFromTo (kp_pair_l k) f b.val d.val := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨f, inj⟩ := (next.2 b (next.1.mem bc)).mp bc
  have raw := KP.kp_injection_image_l l k Subtype.val im.inj im.full inj
  exact ⟨f.val, f.property, fun lf => reg.2 d.val db f.val lf (.inl raw), raw⟩

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ : D.Domain)
local_alias "I" => kp_pair_l k
include h

/-- 有界编码未能读回时，记录发生缺口的具体层次或最小生成鼠模型。 -/
def Dj_obstruction_d (p : M.Models KP) (ω μ δ κ τ η j S A d c : M.Domain) : Prop :=
  (M.mem η d ∧ Dj_miss_order_d p ω κ η A) ∨
  (M.MemberSubset d η ∧ ∃ t, Dj_first_d p ω d S t ∧ Dj_hered_d p ω d t ∧
    ∃ D₀ X V, Rd_triple_d t D₀ X V ∧ Dj_mouse1_d p ω D₀ X V ∧ M.mem κ D₀ ∧ M.mem D₀ d ∧
      (∀ ρ q, Dj_gen1_d p ω D₀ X V ρ q → M.MemberSubset κ ρ) ∧
      ∃ β, Rd_entry_d D₀ β j ∧ M.mem δ β ∧ M.mem β τ ∧ Dj_lower_regular_d p β ∧
        (M.mem β c → ∃ f, Dj_core_d p ω f ∧ ¬ Dj_lower_d p f ∧ M.IsSetInjectionFromTo (kp_pair_l p) f β δ) ∧
        ((Fc_high_d (kp_pair_l p) μ β ∧ Lr_wide_d ω D₀ ∧ Dj_miss_order_d p ω κ D₀ A) ∨
          ∃ i f, M.mem i β ∧ Dj_core_d p ω f ∧ ¬ Dj_lower_d p f ∧ Fn0_d i β f ∧ Dj_unbound_d i β f))

/-- 若 η 已高到能容纳全部凝聚层，缺口由最小的鼠模型见证。
否则直接给出 K 中编码 η 而原像未能同时收进来的那一对关系。 -/
theoremₛ Dj_lift_d.missing_l {Q R} {d c}
    (fail : Dj_failure_d k ω μ τ R) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
    (hd : M.IsHartogsNumber I δ μ) (nc : D.IsHartogsNumber J c ⟨δ, dj_core_ordinal_l Z δ hd.1⟩)
    (mem : (⟨2, dj_compress_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (cv : D.IsCardinal J v) (next : D.IsHartogsNumber J d v)
    (fix : Dj_fixed_d k ω κ j A) (basis : Dj_basis_d k ω τ P) (sp : Rd_entry_d S P j)
    (span : Dj_span_d k ω η S j) (sq : M.IsCartesianProduct I Q κ κ)
    (miss : Dj_missing_d k ω κ Q A) :
    Dj_obstruction_d k ω μ δ κ τ η j S A d.val c.val := by
  have im := dj_core_inner_l Z ω
  have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp next.1
  have card := fail.cardinal_l Z hw inf.1.1
  have small {a : M.Domain} (ad : M.mem a d.val) : Dj_small_d k ω κ a := by
    let r : D.Domain := ⟨a, d.property.transitive_l Z ad⟩
    exact dj_core_small_l Z hw (a := r) (d := v) ((next.2 r (next.1.mem ad)).mp ad)
  by_cases ed : M.mem η d.val
  · exact .inl ⟨ed, h.missing_code_l Z hw rfl card (a := v) h.above h.above h.height h.image card (small ed)⟩
  have de : M.MemberSubset d.val η := by
    rcases KP.ordinal_trichotomy_l k od h.height with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact h.height.transitive d.val lt
    · exact (ed gt).elim
  have wk := h.limit.1.transitive μ h.lower ω wm
  obtain_dep ⟨s, first⟩ := h.first_l C hw span wk cv next de sq miss
  obtain_dep ⟨low, D₀, X, V, tag, m, kd, lt, gen⟩ := h.first_bounds_l C hw wk
    ((fail.limit_l Z hw inf).1.transitive δ (fail.successor_below_l C hw inf hd) κ h.upper)
    cv next fix basis sp (fun _ p => p) first
  have g := h.toLr_map_d
  obtain_dep ⟨β, db⟩ := g.value_l (g.trans η (g.src_l h.image) D₀ (de D₀ lt))
  have bt := (g.mem_l Z hw db h.image).mp (de D₀ lt)
  have big := (g.mem_l Z hw h.move db).mp kd
  have reg := first.lower_regular_l Z hw g mem (fail.limit_l Z hw inf) basis bt sp db tag m
  let b : D.Domain := ⟨β, dj_core_ordinal_l Z β reg.1.1⟩
  refine .inr ⟨de, s, first, low, D₀, X, V, tag, m, kd, lt, gen, β, db, big, bt, reg,
    fun bc => reg.inject_l C hw (b := b) (d := ⟨δ, dj_core_ordinal_l Z δ hd.1⟩) (c := c) big bc nc, ?_⟩
  rcases reg.alternative_l C hw (b := b) with rb | bad
  · have high : ¬ M.CardinalLessOrEqual I β μ := by
      rintro ⟨_, f⟩
      obtainₛ _, g := ⟪δ ↪ β⟫ using I via (reg.1.1.transitive δ big)
      exact hd.not_cardinalLessOrEqual k (ZF.exists_compositionInjection Z I g f)
    have cof := Fc_high_d.of_bound_l I reg.1 (fun _ sub => fail.bounded_l C hw (γ := b) bt rb high sub)
    exact .inl ⟨cof, h.trace wm D₀ β db cof, h.missing_code_l Z hw rfl card (a := v)
      h.above kd (od.mem lt) db rb.isCardinal (small lt)⟩
  · exact .inr bad

end YesMetaZFC.SetTheory.InnerModel
