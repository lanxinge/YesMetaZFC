import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
open scoped YesMetaZFC.Tactic.Slim

/-! # 测度迹上单项有限齐化

取第 ω 步的迭代像，在前 n 个临界点组成的实际元组上读取颜色。
把所得颜色拉回原层便得到测度一齐次集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U i n E : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_stage_d.homogeneous_l (hw : M.IsOmega ω) (st : Dj_stage_d κ X U)
    (cc : Dj_cc_d ω κ U) (hn : M.mem n ω) (ix : M.mem i X) (ex : M.mem E X) :
    ∃ H, M.mem H U ∧
      ((∀ s, Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n → Rd_entry_d i s E) ∨
       (∀ s, Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n → ¬ Rd_entry_d i s E)) := by
  have sample := cc.sample_l C hw st.ordinal st.ultra.base st.tails
  have ow := hw.isOrdinal k
  haveₛ⟨α, oa, step⟩ := KP.ordinal_successor_l k ow
  haveₛ⟨L, Q, G, K, V, rec⟩ := st.iterable_l C hw sample α oa
  have h := (dj_history0_iff_l k).mp rec
  haveₛ⟨o, zero, ow'⟩ := hw.1.1
  have wa := step.predecessor_mem
  have oa' := oa.transitive ω wa o ow'
  haveₛ⟨a, X₀, U₀, c, R, so⟩ := h.at_l oa'
  obtain ⟨rfl, rfl, rfl⟩ := fillₛ h.root via []
  haveₛ⟨b, Y, W, d, S, sw⟩ := h.at_l wa
  haveₛ⟨f, of'⟩ := h.map_l oa' wa (.inr ow')
  chaseₛ [(h.arrow_function_l of' so sw)] at i as ⟨j, _, ij⟩
  chaseₛ [(h.arrow_function_l of' so sw)] at E as ⟨F, _, ef⟩
  obtainₛ t, res := ⟪K ↾ n⟫ using I
  have on' := ow.mem hn
  have dom := res.isDomainOf h.index_domain (oa.transitive n (oa.transitive ω wa _ hn))
  have edge l x (lx : Rd_entry_d l x t) := (res.2 l x).mp lx
  have low l x (lx : Rd_entry_d l x t) := h.index_lt_l Z (ow.transitive n hn l (edge l x lx).1)
    (edge l x lx).2 sw.1
  have ft : M.IsSetFunctionFromTo I t n b :=
    ⟨res.isSetFunction h.index_function, dom, fun l ln =>
      ((dom l).mp ln).imp fun x lx => ⟨low l x lx, lx⟩⟩
  have seeds : Dj_seeds_d Z K ω b n t :=
    ⟨fn0_of_function_l k ft, ⟨⟨⟨on', ft.1, dom⟩, fun l _ x lx =>
      (h.stages ω b Y W d S sw).1.ordinal.mem (low l x lx)⟩, fun l _ q _ lq x y lx qy =>
        h.index_lt_l Z lq (edge l x lx).2 (edge q y qy).2⟩,
      fun l x lx => ⟨l, ow.transitive n hn l (edge l x lx).1, (edge l x lx).2⟩⟩
  let ρ (a B : M.Domain) := envₛ[a, B]
  have par : ∀ l, Rd_entry_d ((ρ i E).bound l) ((ρ j F).bound l) f := by rowₛ
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (y x R) ⟪⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have sat x B y : φ.denote (ρ x B) y ↔ Rd_entry_d x y B := readₛ rd_entry0_sat_l Z.1 ..
  by_cases hit : Rd_entry_d j t F
  · haveₛ⟨H, hu, pos⟩ := h.measure_test_l C hw sample zero so sw of' hn φ _ _ par
      (.inl ⟨t, seeds, fun _ => (sat j F t).mpr hit⟩)
    exact ⟨H, hu, .inl fun s fs inc => (sat i E s).mp (pos s fs inc)⟩
  · let ψ : Delta0UnarySchema 2 := {
      code := closedₛ set! (y x R) ⟪¬ ⌜rd_entry0_m⌝ₚ(x, y, R)⟫
      delta0 := deltaₛ .neg (rd_entry0_delta_l ..) }
    have neg x B y : ψ.denote (ρ x B) y ↔ ¬ Rd_entry_d x y B := by
      simp only [ψ, schema_read, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1]
      rfl
    haveₛ⟨H, hu, pos⟩ := h.measure_test_l C hw sample zero so sw of' hn ψ _ _ par
      (.inl ⟨t, seeds, fun _ => (neg j F t).mpr hit⟩)
    exact ⟨H, hu, .inr fun s fs inc => (neg i E s).mp (pos s fs inc)⟩

end YesMetaZFC.SetTheory.InnerModel
