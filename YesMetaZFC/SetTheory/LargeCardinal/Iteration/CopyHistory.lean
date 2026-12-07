import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyRow
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyQuality
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyAnchor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 保留全部前驱和实际超幂的有限复制历史

历史中的图列以原树序的初段为指标。模型行、全前驱秩段一致性、恒等段的相同历史行、每个交换
方块及每条原扩展器的实际复制边均有原公式。每条已实施的边还保存同一
工作扩展器的质量；工作支撑的严格次序只量化后继已进入历史的操作。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Ic_cell_d / ic_cell_m (r X A π z Z α) in M :=
  ⟪∃ s t, sb_triple(r, X, A, s) ∧ sb_triple(s, π, z, t) ∧ eb_pair(t, Z, α)⟫

theorem Ic_cell_d.unique_l {r X A π z Z α Y B σ u U β : M.Domain}
    (h : Ic_cell_d r X A π z Z α) (g : Ic_cell_d r Y B σ u U β) :
    X = Y ∧ A = B ∧ π = σ ∧ z = u ∧ Z = U ∧ α = β := by
  obtain_dep ⟨s, t, h₀, h₁, h₂⟩ := h
  obtain_dep ⟨s', t', g₀, g₁, g₂⟩ := g
  obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l h₀ g₀
  obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l h₁ g₁
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M h₂ g₂
  exact_pack ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ic_cell_exists_l (hKP : M.Models KP) (X A π z Z α : M.Domain) : ∃ r, Ic_cell_d r X A π z Z α := by
  let I := kp_pair_l hKP
  obtain_dep ⟨t, ht⟩ := I.total Z α
  obtain_dep ⟨p, hp⟩ := I.total z t
  obtain_dep ⟨s, hs⟩ := I.total π p
  obtain_dep ⟨q, hq⟩ := I.total A s
  obtain_dep ⟨r, hr⟩ := I.total X q
  exact_pack ⟨r, s, t, ⟨q, hq, hr⟩, ⟨p, hp, hs⟩, ht⟩

set_predicate Ic_at_d / ic_at_m (H i X A π z Z α) in M :=
  ⟪∃ r, esp_entry(i, r, H) ∧ Ic_cell_d(r, X, A, π, z, Z, α)⟫

theorem Ic_at_d.unique_l (hKP : M.Models KP) {H i X A π z Z α Y B σ u U β : M.Domain}
    (hf : M.IsSetFunction (kp_pair_l hKP) H) (h : Ic_at_d H i X A π z Z α) (g : Ic_at_d H i Y B σ u U β) :
    X = Y ∧ A = B ∧ π = σ ∧ z = u ∧ Z = U ∧ α = β := by
  obtain_dep ⟨r, hr, hc⟩ := h
  obtain_dep ⟨s, hs, sc⟩ := g
  exact hc.unique_l (hf.2 i s r hs hr ▸ sc)

/-- 只比较已经实施的支撑：较后操作的后继必须在当前历史内。 -/
set_predicate Ic_ordered_d / ic_ordered_m (H L n) in M :=
  ⟪∀ i j r X A π z Z α Y B σ u U β ρ ψ a b,
    Ic_at_d(H, i, X, A, π, z, Z, α) → Ic_at_d(H, j, Y, B, σ, u, U, β) →
    KP.succ0_sat_l(r, j) → r ∈ n → esp_entry(i, ρ, L) → esp_entry(j, ψ, L) →
    esp_entry(ρ, a, π) → esp_entry(ψ, b, σ) → i ∈ j → a ∈ b⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Ic_edge_d / ic_edge_m (ω κ L F σ u U Z z v f) in M using I, hZF, hZF.1 :=
  ⟪∃ κ' L' F', esp_entry(κ, κ', σ) ∧ esp_entry(L, L', σ) ∧
    esp_entry(F, F', σ) ∧ it_ultra_sat_l(ω, κ', L', F', z, v, f) ∧
    ea_agree_sat_l(ω, κ', Z, U) ∧ ic_quality_sat_l(ω, κ', L', F', u, U)⟫

structure Ic_history_d (ω T Q G E L n H S Q' G' : M.Domain) : Prop where
  diagram : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω n S Q' G'
  order : ∀ i j, Rd_entry_d i j S ↔ Rd_entry_d i j T ∧ M.mem j n
  function : M.IsSetFunction I H
  domain : M.IsDomainOf I n H
  rows : ∀ i r, Rd_entry_d i r H → ∃ c X A π z Z α, Ic_cell_d r X A π z Z α ∧
    Rd_entry_d i c Q ∧ Rd_entry_d i z Q' ∧ Ic_row_d hZF ω c X A π z Z α
  past : ∀ i j X A π z Z α Y B σ u U β, Ic_at_d H i X A π z Z α → Ic_at_d H j Y B σ u U β →
    M.mem i j → Ic_past_d I Q L i j X A π Y B σ
  cuts : ∀ i j X A π z Z α Y B σ u U β g, Ic_at_d H i X A π z Z α → Ic_at_d H j Y B σ u U β →
    It_map_d G' i j g → Rd_entry_d A B g
  squares : ∀ i j X A π z Z α Y B σ u U β f g, Ic_at_d H i X A π z Z α → Ic_at_d H j Y B σ u U β →
    It_map_d G i j f → It_map_d G' i j g → ∀ x x' y y',
      Rd_entry_d x x' π → Rd_entry_d x y f → Rd_entry_d x' y' g → Rd_entry_d y y' σ
  steps : ∀ i j k H₀ B σ u U β X A π z Z α P C τ v V γ p κ ρ F f,
    M.SuccessorOf j i → It_pred_d T k j → Ic_at_d H i H₀ B σ u U β → Ic_at_d H k X A π z Z α →
    Ic_at_d H j P C τ v V γ → Rd_entry_d i p E → It_payload_d p κ ρ F → It_map_d G' k j f →
      Ic_edge_d hZF ω κ ρ F σ u U Z z v f
  pads : ∀ i j p, M.SuccessorOf j i → M.mem j n → Rd_entry_d i p E → (∀ x, ¬ M.mem x p) →
    (∀ r, Rd_entry_d i r H ↔ Rd_entry_d j r H) ∧
      ∀ f x y, It_map_d G' i j f → Rd_entry_d x y f → x = y
  increasing : Ic_ordered_d H L n

set_predicate Ic_history_native_d / ic_history_m (ω T Q G E L n H S Q' G') in M using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies ic_history_read_l :=
  ⟪it_diagram_sat_l(ω, n, S, Q', G') ∧
    (∀ i j, esp_entry(i, j, S) ↔ esp_entry(i, j, T) ∧ j ∈ n) ∧
    esp_function(H) ∧ esp_domain(n, H) ∧
    (∀ i r, esp_entry(i, r, H) → ∃ c X A π z Z α, Ic_cell_d(r, X, A, π, z, Z, α) ∧
    esp_entry(i, c, Q) ∧ esp_entry(i, z, Q') ∧ Ic_row_d(ω, c, X, A, π, z, Z, α)) ∧
    (∀ i j X A π z Z α Y B σ u U β,
    Ic_at_d(H, i, X, A, π, z, Z, α) → Ic_at_d(H, j, Y, B, σ, u, U, β) → i ∈ j →
    ic_past_sat_l(Q, L, i, j, X, A, π, Y, B, σ)) ∧
    (∀ i j X A π z Z α Y B σ u U β g,
    Ic_at_d(H, i, X, A, π, z, Z, α) → Ic_at_d(H, j, Y, B, σ, u, U, β) →
    It_map_d(G', i, j, g) → esp_entry(A, B, g)) ∧
    (∀ i j X A π z Z α Y B σ u U β f g,
    Ic_at_d(H, i, X, A, π, z, Z, α) → Ic_at_d(H, j, Y, B, σ, u, U, β) →
    It_map_d(G, i, j, f) → It_map_d(G', i, j, g) → ∀ x x' y y',
    esp_entry(x, x', π) → esp_entry(x, y, f) → esp_entry(x', y', g) → esp_entry(y, y', σ)) ∧
    (∀ i j k H₀ B σ u U β X A π z Z α P C τ v V γ p κ ρ F f,
    KP.succ0_sat_l(j, i) → it_pred_sat_l(T, k, j) →
    Ic_at_d(H, i, H₀, B, σ, u, U, β) → Ic_at_d(H, k, X, A, π, z, Z, α) →
    Ic_at_d(H, j, P, C, τ, v, V, γ) → esp_entry(i, p, E) → It_payload_d(p, κ, ρ, F) →
    It_map_d(G', k, j, f) → Ic_edge_d(ω, κ, ρ, F, σ, u, U, Z, z, v, f)) ∧
    (∀ i j p, KP.succ0_sat_l(j, i) → j ∈ n → esp_entry(i, p, E) → (∀ x, ¬ x ∈ p) →
    (∀ r, esp_entry(i, r, H) ↔ esp_entry(j, r, H)) ∧
    (∀ f x y, It_map_d(G', i, j, f) → esp_entry(x, y, f) → esp_eq(x, y))) ∧ Ic_ordered_d(H, L, n)⟫

theorem ic_history_sat_l {d} (η : Env M d) (ω T Q G E L n H S Q' G' : Term d) :
    Formula.satisfies η (ic_history_m ω T Q G E L n H S Q' G') ↔ Ic_history_d hZF
      (ω.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η) (L.eval η) (n.eval η)
      (H.eval η) (S.eval η) (Q'.eval η) (G'.eval η) := by
  rw [ic_history_read_l hZF]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
    fun h => ⟨h.diagram, h.order, h.function, h.domain, h.rows, h.past, h.cuts, h.squares, h.steps, h.pads, h.increasing⟩⟩

theorem Ic_history_d.row_l {ω T Q G E L n H S Q' G' i X A π z Z α : M.Domain}
    (h : Ic_history_d hZF ω T Q G E L n H S Q' G') (hi : Ic_at_d H i X A π z Z α) :
    ∃ c, Rd_entry_d i c Q ∧ Rd_entry_d i z Q' ∧ Ic_row_d hZF ω c X A π z Z α := by
  obtain_dep ⟨r, hr, cell⟩ := hi
  obtain_dep ⟨c, Y, B, σ, u, U, β, cell', hc, hz, row⟩ := h.rows i r hr
  obtain_dep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := cell'.unique_l cell
  exact ⟨c, hc, hz, row⟩

theorem Ic_history_d.at_l {ω T Q G E L n H S Q' G' i : M.Domain}
    (h : Ic_history_d hZF ω T Q G E L n H S Q' G') (hi : M.mem i n) :
    ∃ c X A π z Z α, Ic_at_d H i X A π z Z α ∧ Rd_entry_d i c Q ∧ Rd_entry_d i z Q' ∧ Ic_row_d hZF ω c X A π z Z α := by
  obtain_dep ⟨r, hr⟩ := (h.domain i).mp hi
  obtain_dep ⟨c, X, A, π, z, Z, α, cell, hc, hz, row⟩ := h.rows i r hr
  exact_pack ⟨c, X, A, π, z, Z, α, ⟨r, hr, cell⟩, hc, hz, row⟩

theorem Ic_row_d.start_l {ω c X A π z Z α o θ T Q G E L : M.Domain}
    (row : Ic_row_d hZF ω c X A π z Z α) (tree : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω θ T Q G)
    (ho : ∀ x, ¬ M.mem x o) (hc : Rd_entry_d o c Q) :
    ∃ m H S Q' G', M.SuccessorOf m o ∧ Ic_history_d hZF ω T Q G E L m H S Q' G' ∧ Ic_at_d H o X A π z Z α := by
  have data := row
  obtain_dep ⟨_, _, V, _, _, K, _, _, hz, _, full, hA, _⟩ := data
  obtain_dep ⟨o₀, m, S, Q', G', ho₀, hm, root⟩ := it_root_l hZF (it_source_mem_l hZF hz full.source)
  have eq := hZF.1.eq_of_same_members o₀ o (fun x => iff_of_false (ho₀ x) (ho x))
  subst o₀
  have one i (hi : M.mem i m) : i = o := ((hm i).mp hi).elim (fun h => (ho i h).elim) (hZF.1.eq_of_same_members i o)
  obtain_dep ⟨r, cell⟩ := ic_cell_exists_l (ZF.modelsKP hZF) X A π z Z α
  obtain_dep ⟨C, cs⟩ := KP.exists_singleton (ZF.modelsKP hZF) r
  obtain_dep ⟨H, hf, hs⟩ := ZF.exists_constantFunction hZF I (source := m) ((cs r).mpr rfl)
  have top : Ic_at_d H o X A π z Z α := ⟨r, (hs o r).mpr ⟨hm.predecessor_mem, rfl⟩, cell⟩
  have index {i Y B σ u U β} (hi : Ic_at_d H i Y B σ u U β) : i = o := by
    obtain_dep ⟨t, ht, _⟩ := hi
    exact one i (hf.input_mem_of_pairMember ht)
  have order i j : Rd_entry_d i j S ↔ Rd_entry_d i j T ∧ M.mem j m := by
    constructor
    · intro hij
      obtain_dep ⟨hi, hj⟩ := root.diagram.order.bound i j hij
      have ei := one i hi
      have ej := one j hj
      subst i j
      exact ⟨tree.order.refl o ((tree.model_domain o).mpr ⟨c, hc⟩), hm.predecessor_mem⟩
    · rintro ⟨hij, hj⟩
      have ej := one j hj
      subst j
      have ei := (tree.order.forward i o hij).elim id (fun hi => (ho i hi).elim)
      subst i
      exact root.diagram.order.refl o hm.predecessor_mem
  refine_pack ⟨m, H, S, Q', G', hm, ⟨root.diagram, order, hf.1, hf.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, top⟩
  · intro i t ht
    obtain_dep ⟨hi, et⟩ := (hs i t).mp ht
    have ei := one i hi
    subst i t
    exact_pack ⟨c, X, A, π, z, Z, α, cell, hc, root.root o ho, row⟩
  · intro i j X₁ A₁ π₁ z₁ Z₁ α₁ X₂ A₂ π₂ z₂ Z₂ α₂ ai aj hij
    exact (ho i (index aj ▸ hij)).elim
  · intro i j X₁ A₁ π₁ z₁ Z₁ α₁ X₂ A₂ π₂ z₂ Z₂ α₂ g ai aj hg
    have ei := index ai
    have ej := index aj
    subst i j
    rw [(ai.unique_l (ZF.modelsKP hZF) hf.1 top).2.1, (aj.unique_l (ZF.modelsKP hZF) hf.1 top).2.1]
    have e := root.diagram.elementary o o g z Z V z Z V hg (root.root o ho) (root.root o ho) hz.1 hz.1
    obtain_dep ⟨B, _, hab⟩ := e.1.1.2.2 A hA
    exact (root.diagram.identity o g hg A B hab).symm ▸ hab
  · intro i j X₁ A₁ π₁ z₁ Z₁ α₁ X₂ A₂ π₂ z₂ Z₂ α₂ f g ai aj hfi hgi x x' y y' hxx hxy hyy
    have ei := index ai
    have ej := index aj
    subst i j
    have eq := ai.unique_l (ZF.modelsKP hZF) hf.1 aj
    exact tree.identity o f hfi x y hxy ▸ root.diagram.identity o g hgi x' y' hyy ▸ eq.2.2.1 ▸ hxx
  · intro i j k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ succ _ _ _ aj
    exact (ho i (index aj ▸ succ.predecessor_mem)).elim
  · intro i j p succ hj _ _
    exact (ho i (one j hj ▸ succ.predecessor_mem)).elim

  · intro i j r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ succ hr
    exact (ho j (one r hr ▸ succ.predecessor_mem)).elim

end YesMetaZFC.SetTheory.LargeCardinal
