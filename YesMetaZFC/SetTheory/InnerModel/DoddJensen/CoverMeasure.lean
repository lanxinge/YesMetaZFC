import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHull
import YesMetaZFC.Model.SetTheory.LevyReflection.Derived

/-! # 覆盖小壳的正规测度

只在源模型实际具有的子集上作二择。回归函数在像中的临界点处给出常值，
每个低序数的尾集也在这个测度中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
open FilterZF
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω μ δ κ B j U : M.Domain} {Φ : List Lr_formula}
  (hw : M.IsOmega ω) (h : Dj_hull_map_d k ω μ δ κ B j Φ)
include hw h

theoremₛ Dj_hull_map_d.regressive_l {A f} (u : Ed_filter_d I j κ κ U)
    (au : M.mem A U) (fb : M.mem f B) (old : ∀ i, M.mem i A → ∃ y, M.mem y i ∧ Rd_entry_d i y f) :
    ∃ y V, M.mem y κ ∧ M.mem V U ∧ ∀ i, M.mem i V → Rd_entry_d i y f := by
  have g := h.toLr_map_d
  obtain_dep ⟨_, T, at', kt⟩ := (u A).mp au
  obtain_dep ⟨F, ff⟩ := g.value_l fb
  let p : Formula 1 2 := Formula.forallMem (.bound 1)
    (Formula.existsMem .newest (rd_entry0_m (.bound 1) .newest (.bound 2)))
  let η (a b : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => a), fun _ => a⟩
  have sat a b : Formula.satisfies (η a b) p ↔
      ∀ i, M.mem i a → ∃ y, M.mem y i ∧ Rd_entry_d i y b := by
    simp only [p, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have transfer := g.delta_l Z hw p (by simp -implicitDefEqProofs [p])
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (η A f) (η T F) (Fin.cases ff (fun _ => at'))
  obtain_dep ⟨y, yk, ky⟩ := (sat T F).mp (transfer.mp ((sat A f).mpr old)) κ kt
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have read a b i : ψ.toUnarySchema.denote (η a b) i ↔ Rd_entry_d i b a := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨V, _, spec, large⟩ := g.derived_l Z hw h.move h.upper u ψ (η f y) (η F y)
    (Fin.cases (h.fixed y yk) (fun _ => ff))
  exact ⟨y, V, yk, large.mpr ((read F y κ).mpr ky), fun i iv => (read f y i).mp ((spec i).mp iv).2⟩

theoremₛ Dj_hull_map_d.tails_l (u) (x : M.Domain) (xk : M.mem x κ) :
    ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i := by
  let η : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem .. }
  have read i : φ.toUnarySchema.denote η i ↔ M.mem x i := readₛ Formula.satisfies_mem_iff ..
  obtain_dep ⟨A, _, cut, big⟩ := h.toLr_map_d.derived_l Z hw h.move h.upper u φ η η (fun _ => h.fixed x xk)
  exact ⟨A, by balance [big.mpr] , fun i hi => (read i).mp ((cut i).mp hi).2⟩

theoremₛ Dj_hull_map_d.measure_l :
    ∃ U, Ed_filter_d I j κ κ U ∧ Sf_ultra_d B κ U := by
  have g := h.toLr_map_d
  obtain_dep ⟨_, _, tv, emb⟩ := g.unmarked_l Z
  have cl := rt_rd_closed_l g.trans g.ne_l (KPi.models_iff_l.mp g.native).1 k
  obtain_dep ⟨_, U, field, u, ultra⟩ := ed_source_ultrafilter_l I Z hw emb g.trans tv cl h.move h.upper
  exact ⟨U, u, ultra.source_l field⟩

omit hw h in
/-- 正规性只在指定的一族集合和关系上检验。U 还可以包含这族以外的正集。 -/
structure Dj_normal_d (κ B U : M.Domain) : Prop where
  ordinal : M.IsOrdinal κ
  ultra : Sf_ultra_d B κ U
  tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i
  press : ∀ ⦃A f⦄, M.mem A U → M.mem f B → (∀ i, M.mem i A → ∃ y, M.mem y i ∧ Rd_entry_d i y f) →
    ∃ y V, M.mem y κ ∧ M.mem V U ∧ ∀ i, M.mem i V → Rd_entry_d i y f

theoremₛ Dj_hull_map_d.normal_l (u) : Dj_normal_d κ B U := by
  obtain_dep ⟨V, v, ultra⟩ := h.measure_l Z hw
  obtain rfl := ed_filter_unique_l I Z.1 v u
  exact ⟨h.limit.1,ultra,h.tails_l Z hw u,fun _ _ => h.regressive_l Z hw u⟩

omit hw h in
/-- 只检验 Y 内 κ 的子集与 κ 上的二元关系，无需把整个 Y 放进小壳。 -/
theoremₛ Dj_normal_d.stage_l {Y Q} (m : Dj_normal_d κ B U)
    (ly : Ra_level_d U Y) (ky : M.mem κ Y) (sq : M.IsCartesianProduct I Q κ κ)
    (has : ∀ x, M.mem x Y → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x B) :
    Dj_stage_d κ Y U := by
  have ultra := m.ultra
  refine ⟨ly, m.ordinal, ky, ⟨ultra.base, ultra.proper,
    fun a b au by' bk => ultra.upward a b au (has b by' (.inl bk)) bk, ?_⟩, ?_, m.tails⟩
  · intro a b ay ak by' diff
    have bk : M.MemberSubset b κ := fun i hi => ((diff i).mp hi).1
    balance [ultra.decides, (has a ay (.inl ak)), (has b by' (.inl bk))]
  intro A f au fy ff reg
  obtain_dep ⟨a, oa, lev⟩ := ly
  have qy : M.mem Q Y := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1 .prod κ κ κ ky ky ky Q
    (fun z => (sq z).trans ⟨fun ⟨i, hi, x, hx, pair⟩ => ⟨i, x, hi, hx, pair⟩,
      fun ⟨i, x, hi, hx, pair⟩ => ⟨i, hi, x, hx, pair⟩⟩)
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => Q, fun _ => Q⟩
  obtain_dep ⟨g, gy, sep⟩ := ja_separation_l Z oa lev fy φ ρ (fun _ => qy)
  have cut z : M.mem z g ↔ M.mem z f ∧ M.mem z Q :=
    (sep z).trans (and_congr_right fun _ => readₛ Formula.satisfies_mem_iff ..)
  have gb := has g gy (.inr (fun z hz => ((cut z).mp hz).2))
  have hit i (ia : M.mem i A) : ∃ y, M.mem y i ∧ Rd_entry_d i y g := by
    have ik := ultra.base.bounds A au i ia
    obtain_dep ⟨y, _, iy⟩ := ff.2.1 i ik
    have yi := reg i y ia iy
    obtain_dep ⟨p, pair, pf⟩ := iy
    have pq := (sq p).mpr ⟨i, ik, y, m.ordinal.transitive i ik y yi, pair⟩
    exact ⟨y, yi, p, pair, (cut p).mpr ⟨pf, pq⟩⟩
  obtain_dep ⟨y, D, yk, du, val⟩ := m.press au gb hit
  refine ⟨y, D, yk, du, fun i hi => ?_⟩
  obtain_dep ⟨p, pair, pg⟩ := val i hi
  exact ⟨p, pair, ((cut p).mp pg).1⟩

end YesMetaZFC.SetTheory.InnerModel
