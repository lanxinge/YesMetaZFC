import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryStep

/-! # 单测度迭代递归到首个不良基阶段

每个长度要么有规范历史，要么在严格较短的长度首次遇到不良基商。
递归在对象模型内部进行，分离缺失历史的长度后用其最小元确定停点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_has_history0_d / dj_has_history_m (D X U α) in M using k :=
  ⟪∃ L Q G K V, Dj_history0_d(D, X, U, α, L, Q, G, K, V)⟫

variable (k : M.Models KP) in
set_predicate Dj_history_stop_d / dj_history_stop_m (α L Q G K V) in M using k, k.1 :=
  ⟪(∃ i a X U c R, KP.succ0_sat_l(α, i) ∧ Dj_at_d(Q, K, V, i, a, X, U, c, R) ∧ Dj_succ_fail_d(a, X, U)) ∨
    (Formula.satisfies_isLimitOrdinal_iff(α) ∧ Dj_limit_fail_d(α, L, Q, G))⟫

/-- 由实际历史读出的不良基商阻止任何包含该阶段的规范历史。 -/
theorem Dj_history_d.stop_l (Z : M.Models ZF) {D X U α L Q G K V β l q g a u : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (fail : Dj_history_stop_d α L Q G K V) (hb : M.mem α β)
    (long : Dj_history_d (ZF.modelsKP Z) D X U β l q g a u) : False := by
  let k := ZF.modelsKP Z
  have sub := long.diagram.order.ordinal.transitive α hb
  have pref := long.compare_prefix_l Z h sub
  obtain_dep ⟨b, Y, W, d, S, tip⟩ := long.at_l hb
  rcases fail with ⟨i, a₀, X₀, U₀, c, R, si, st, bad⟩ | ⟨lim, bad⟩
  · have old : Dj_at_d q a u i a₀ X₀ U₀ c R :=
      ⟨((pref.2.2.2.2.1.2 i a₀).mp st.1).2, ((pref.2.2.2.2.2.2 i U₀).mp st.2.1).2,
        ((pref.2.2.1.2 i c).mp st.2.2.1).2, st.2.2.2⟩
    obtain_dep ⟨_, _, next⟩ := long.successor i α a₀ X₀ U₀ c R b Y W d S si old tip
    balance [dj_succ_disjoint_l]
  · obtain_dep ⟨l', q', g', a', u', P, p, next, _⟩ := long.limit α b Y W d S lim tip
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pref.unique_l k p
    balance [dj_limit_disjoint_l]

/-- 同一源层的停点唯一，且停点处的五张前缀表逐项相同。 -/
theorem Dj_history_d.stop_unique_l (Z : M.Models ZF) {D X U α L Q G K V β l q g a u : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ha : Dj_history_stop_d α L Q G K V)
    (p : Dj_history_d (ZF.modelsKP Z) D X U β l q g a u) (hb : Dj_history_stop_d β l q g a u) :
    α = β ∧ L = l ∧ Q = q ∧ G = g ∧ K = a ∧ V = u := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.diagram.order.ordinal p.diagram.order.ordinal with rfl | lt | gt
  · exact ⟨rfl, h.unique_l Z p⟩
  · exact (h.stop_l Z ha lt p).elim
  · exact (p.stop_l Z hb gt h).elim

/-- 给定请求长度，构造该长度历史，或读出首个不良基阶段的规范前缀与商。 -/
theorem dj_history_recursion_l (Z : M.Models ZF) {D X U α : M.Domain} (oα : M.IsOrdinal α)
    (stage : Dj_stage_d D X U) :
    let k := ZF.modelsKP Z
    (∃ L Q G K V, Dj_history_d k D X U α L Q G K V) ∨
    ∃ β L Q G K V, M.mem β α ∧ Dj_history_d k D X U β L Q G K V ∧ Dj_history_stop_d β L Q G K V := by
  let k := ZF.modelsKP Z
  let F β := ∃ L Q G K V, Dj_history_d k D X U β L Q G K V
  change F α ∨ _
  classical
  by_cases good : F α
  · exact .inl good
  · right
    obtain_dep ⟨α', oα', sα⟩ := KP.ordinal_successor_l k oα
    let φ : UnarySchema 3 := {code := closedₛ dj_has_history_m (.bound 1) (.bound 2) (.bound 3) .newest}
    let ρ : Env M 3 := ⟨fun i => [D, X, U].get i, fun _ => α⟩
    have read β : φ.denote ρ β ↔ F β := by
      have e : φ.denote ρ β ↔ Dj_has_history0_d k D X U β := by
        simp only [φ, schema_eval, dj_has_history_sat_l k]; rfl
      exact e.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => dj_history0_iff_l k)
    obtain_dep ⟨B, spec⟩ := ZF.separation_exists_d Z φ.neg ρ α'
    have bad β : M.mem β B ↔ M.mem β α' ∧ ¬ F β := by
      rw [spec, UnarySchema.denote_neg, read]
    obtain_dep ⟨μ, hm, first⟩ := KP.mem_minimal_exists_d k ⟨α, (bad α).mpr ⟨sα.predecessor_mem, good⟩⟩
    have ⟨hmα, absent⟩ := (bad μ).mp hm
    have old i (hi : M.mem i μ) : F i := Classical.byContradiction fun n =>
      first i ((bad i).mpr ⟨oα'.transitive μ hmα i hi, n⟩) hi
    have want {β : M.Domain} (hb : M.mem β μ) : M.mem β α := by
      rcases (sα μ).mp hmα with inside | eq
      · balance [oα.transitive]
      · exact (eq β).mp hb
    rcases (oα'.mem hmα).classify Z.1 with zero | ⟨β, oβ, suc⟩ | lim
    · obtain_dep ⟨ν, L, Q, G, K, V, hn, root, _⟩ := dj_history_root_l Z zero stage
      obtain_dep ⟨l, q, g, a, u, p⟩ := dj_prefix_exists_l Z μ L Q G K V
      exact (absent ⟨l, q, g, a, u, root.prefix_l (oα'.mem hmα) (fun x hx => (zero x hx).elim) p⟩).elim
    · have hβ := suc.predecessor_mem
      have align {ν : M.Domain} (hn : M.SuccessorOf ν β) : ν = μ :=
        Z.1.eq_of_same_members ν μ fun i => (hn i).trans (suc i).symm
      rcases oβ.classify Z.1 with zero | ⟨i, _, pre⟩ | lim
      · obtain_dep ⟨ν, L, Q, G, K, V, hn, root, _⟩ := dj_history_root_l Z zero stage
        exact (absent ⟨L, Q, G, K, V, align hn ▸ root⟩).elim
      · obtain_dep ⟨L, Q, G, K, V, h⟩ := old β hβ
        obtain_dep ⟨a, Y, W, c, R, si⟩ := h.at_l pre.predecessor_mem
        obtain_dep ⟨r, result, _⟩ := dj_succ_out_total_l Z (h.stages i a Y W c R si).1
        rcases result with ⟨b, T, N, f, _, _, _, next⟩ | ⟨_, fail⟩
        · obtain_dep ⟨ν, l, q, g, k', u, hn, extend, _⟩ := dj_history_successor_l Z h pre si next
          exact (absent ⟨l, q, g, k', u, align hn ▸ extend⟩).elim
        · exact ⟨β, L, Q, G, K, V, want hβ, h, .inl ⟨i, a, Y, W, c, R, pre, si, fail⟩⟩
      · obtain_dep ⟨L, Q, G, K, V, h⟩ := old β hβ
        obtain_dep ⟨r, result, _⟩ := dj_limit_out_total_l Z (h.elementary_l Z) lim.2.1
        rcases result with ⟨b, Y, W, P, _, _, _, next⟩ | ⟨_, fail⟩
        · obtain_dep ⟨ν, l, q, g, k', u, hn, extend, _⟩ := dj_history_limit_l Z h lim next
          exact (absent ⟨l, q, g, k', u, align hn ▸ extend⟩).elim
        · exact ⟨β, L, Q, G, K, V, want hβ, h, .inr ⟨lim, fail⟩⟩
    · exact (absent (dj_history_union_l Z lim old)).elim

variable (k : M.Models KP) in
set_predicate Dj_iterable_d / dj_iterable_m (D X U) in M using k :=
  ⟪∀ α, KP.ord0_sat_l(α) → Dj_has_history0_d(D, X, U, α)⟫

/-- 一个实际源层可迭代，当且仅当它没有不良基停点。 -/
theorem dj_iterable_iff_l (Z : M.Models ZF) {D X U : M.Domain} (stage : Dj_stage_d D X U) :
    let k := ZF.modelsKP Z
    Dj_iterable_d k D X U ↔
      ¬ ∃ α L Q G K V, Dj_history_d k D X U α L Q G K V ∧ Dj_history_stop_d α L Q G K V := by
  let k := ZF.modelsKP Z
  constructor
  · rintro h ⟨α, L, Q, G, K, V, p, fail⟩
    obtain_dep ⟨β, ob, hs⟩ := KP.ordinal_successor_l k p.diagram.order.ordinal
    obtain_dep ⟨l, q, g, a, u, longer⟩ := h β ob
    exact p.stop_l Z fail hs.predecessor_mem ((dj_history0_iff_l k).mp longer)
  · intro h α oα
    rcases dj_history_recursion_l Z oα stage with ⟨L, Q, G, K, V, p⟩ | ⟨β, L, Q, G, K, V, _, p, fail⟩
    · exact ⟨L, Q, G, K, V, (dj_history0_iff_l k).mpr p⟩
    · exact (h ⟨β, L, Q, G, K, V, p, fail⟩).elim

end YesMetaZFC.SetTheory.InnerModel
