import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable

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
  have sample := st.sample_l C hw cc
  have ow := hw.isOrdinal k
  obtain_dep ⟨α, oa, step⟩ := KP.ordinal_successor_l k ow
  obtain_dep ⟨L, Q, G, K, V, rec⟩ := st.iterable_l C hw sample α oa
  have h := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨o, zero, ow'⟩ := hw.1.1
  have wa := step.predecessor_mem
  have oa' := oa.transitive ω wa o ow'
  obtain_dep ⟨a, X₀, U₀, c, R, so⟩ := h.at_l oa'
  obtain ⟨rfl, rfl, rfl⟩ := h.root o a X₀ U₀ c R zero so
  obtain_dep ⟨b, Y, W, d, S, sw⟩ := h.at_l wa
  obtain_dep ⟨f, of'⟩ := h.map_l oa' wa (.inr ow')
  obtain_dep ⟨j, _, ij⟩ := (h.arrow_function_l of' so sw).2.2 i ix
  obtain_dep ⟨F, _, ef⟩ := (h.arrow_function_l of' so sw).2.2 E ex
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
  let ρ (a B : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => B), fun _ => a⟩
  have par : ∀ l, Rd_entry_d ((ρ i E).bound l) ((ρ j F).bound l) f := Fin.cases ij (fun _ => ef)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have sat x B y : φ.denote (ρ x B) y ↔ Rd_entry_d x y B := readₛ rd_entry0_sat_l Z.1 ..
  by_cases hit : Rd_entry_d j t F
  · obtain_dep ⟨H, hu, pos⟩ := h.measure_test_l C hw sample zero so sw of' hn φ _ _ par
      (.inl ⟨t, seeds, fun _ => (sat j F t).mpr hit⟩)
    exact ⟨H, hu, .inl fun s fs inc => (sat i E s).mp (pos s fs inc)⟩
  · let ψ : Delta0UnarySchema 2 := {
      code := closedₛ .neg (rd_entry0_m (.bound 1) .newest (.bound 2))
      delta0 := deltaₛ .neg (rd_entry0_delta_l ..) }
    have neg x B y : ψ.denote (ρ x B) y ↔ ¬ Rd_entry_d x y B := by
      simp only [ψ, schema_read, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨H, hu, pos⟩ := h.measure_test_l C hw sample zero so sw of' hn ψ _ _ par
      (.inl ⟨t, seeds, fun _ => (neg j F t).mpr hit⟩)
    exact ⟨H, hu, .inr fun s fs inc => (neg i E s).mp (pos s fs inc)⟩

end YesMetaZFC.SetTheory.InnerModel
