import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawOwnedCopy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 源内有界代表及其求值图的传输

相对幂集和函数池由源量词刻画；节点的完备性则是有界陈述。
因此传输覆盖目标的全部合法代表，不要求目标中的代表逐个来自原源。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Eb_pool_d.map_l {ω κ κ' L L' K K' X R Y S c d σ B B' J J' P P' G G' A A'}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hσ : Smap_d I ω c d X Y σ)
    (hωX : M.mem ω X) (hκ : Rd_entry_d κ κ' σ) (hL : Rd_entry_d L L' σ) (hK : Rd_entry_d K K' σ)
    (hB : Rd_entry_d B B' σ) (hJ : Rd_entry_d J J' σ) (hP : Rd_entry_d P P' σ)
    (hG : Rd_entry_d G G' σ) (hA : Rd_entry_d A A' σ) (pool : Eb_pool_d ω κ L X B J K P G A) :
    Eb_pool_d ω κ' L' Y B' J' K' P' G' A' := by
  haveₛ ωσ := hσ.omega_l via []
  have out {a b} (h : Rd_entry_d a b σ) : M.mem b Y := hσ.1.1.output_mem_of_pairMember h
  refine_pack ⟨out hJ, out hP, out hG, out hA, ?_, ?_, ?_⟩
  · balance [hσ.power_l hZF, pool.subsets]
  · let φ := set! (v w z u) ⟪v ∈ w ↔ ∀ p ∈ v, ∃ x ∈ z, ∃ y ∈ u, ⌜kpair0_m⌝ₚ(p, x, y)⟫
    have tr := hσ.forall_delta_l hZF hω hX hY hm hn φ
      (by closedₛ)
      (.iff (.mem ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
      { envₛ[G, K, B] with free := fun _ => B }
      { envₛ[G', K', B'] with free := fun _ => B' } (by rowₛ)
    simp only [φ, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, kpair0_sat_l hZF.1] at tr
    have read := tr.mp (fun f hf => (pool.graphs f).trans ⟨And.right, fun hs => ⟨hf, hs⟩⟩)
    exact fun f => ⟨fun hf => ⟨hY G' (out hG) f hf, by balance [Iff.mp, read, hY, out]⟩,
      fun ⟨hf, hs⟩ => (read f hf).mpr hs⟩
  · -- 有界的生成条款把目标中每个合法支撑与函数配成节点。
    let φ := set! (x P G J B K a κ ω) ⟪(∀ r ∈ x, ⌜eb_node_m⌝ₚ(ω, κ, a, K, B, J, G, P, r)) ∧ ∀ r ∈ J,
      ∀ s ∈ G, ∀ t ∈ ω, ∀ d ∈ P, ⌜fn0_m⌝ₚ(t, a, r) ∧ ⌜eb_space_m⌝ₚ(κ, K, t, d) ∧ ⌜fn0_m⌝ₚ(d, B, s) →
      ∃ p ∈ x, ⌜kpair0_m⌝ₚ(p, r, s)⟫
    have tr := smap_delta_l I hZF hω hX hY hm hn hσ φ
      (by closedₛ)
      (.conj (.forallMem _ (eb_node_delta_l ..)) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (.conj (fn0_delta_l ..) (.conj (eb_space_delta_l ..) (fn0_delta_l ..)))
          (.existsMem _ (kpair0_delta_l ..))))))))
      { envₛ[A, P, G, J, B, K, L, κ, ω] with free := fun _ => ω }
      { envₛ[A', P', G', J', B', K', L', κ', ω] with free := fun _ => ω }
      (by rowₛ)
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_existsMem_iff, eb_node_sat_l hZF.1, eb_space_sat_l hZF.1, fn0_sat_l hZF.1, kpair0_sat_l hZF.1] at tr
    have read := tr.mp ⟨fun u hu => (pool.nodes u).mp hu, fun a ha f hf n hn D hd h => by
      obtain_dep ⟨u, pair⟩ := (I).total a f
      exact ⟨u, (pool.nodes u).mpr ⟨a, ha, f, hf, pair, n, hn, D, hd, h⟩, pair⟩⟩
    intro u
    refine ⟨read.1 u, ?_⟩
    rintro ⟨a, ha, f, hf, pair, n, hn, D, hd, ff, space, gf⟩
    obtain_dep ⟨v, hv, pair'⟩ := read.2 a ha f hf n hn D hd ⟨ff, space, gf⟩
    exact kpair_unique_l M hZF.1 pair' pair ▸ hv

/-- 全部节点、原测度关系与递归求值方程一同传输，保留给定求值图的实际像。 -/
theoremₛ Eb_collapse_d.map_l {ω κ κ' L L' K K' X R Y S c d σ B B' F F' A A' Q Q' Z Z' e e'}
    (hω hX hY hm hn hσ)
    (theory : Sc_theory_d I ω Y S) (hωX hκ hL hK hB) (hF : Rd_entry_d F F' σ) (hA)
    (hQ : Rd_entry_d Q Q' σ) (hZ : Rd_entry_d Z Z' σ) (he : Rd_entry_d e e' σ)
    (collapse : Eb_collapse_d ω κ L K X B F A Q Z e) : Eb_collapse_d ω κ' L' K' Y B' F' A' Q' Z' e' := by
  obtain_dep ⟨J, P, G, U, V, pool, indices, hU, hV, _, _, range, membership, shape, edges, wc, member⟩ := collapse
  chaseₛ [hσ.1, pool.indices] at J as ⟨J', _, hJ⟩
  chaseₛ [hσ.1, pool.powers] at P as ⟨P', _, hP⟩
  chaseₛ [hσ.1, pool.functions] at G as ⟨G', _, hG⟩
  chaseₛ [hσ.1] at U as ⟨U', hU', hUU⟩
  chaseₛ [hσ.1] at V as ⟨V', hV', hVV⟩
  haveₛ ωσ := hσ.omega_l via []
  have pool' := pool.map_l hZF hω hX hY hm hn hσ hωX hκ hL hK hB hJ hP hG hA
  have indices' := ep_indices_map_l hZF hω hX hY hm hn hσ theory hωX hL hJ indices
  have shape' : ∀ p, M.mem p Q' → ∃ u, M.mem u A' ∧ ∃ v, M.mem v A' ∧ KPair_d M p u v := by
    let φ := set! (z u) ⟪∀ p ∈ z, ∃ x ∈ u, ∃ y ∈ u, ⌜kpair0_m⌝ₚ(p, x, y)⟫
    have tr := smap_delta_l I hZF hω hX hY hm hn hσ φ
      (by closedₛ)
      (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
      ⟨Fin.cases Q (fun _ => A), fun _ => A⟩ ⟨Fin.cases Q' (fun _ => A'), fun _ => A'⟩ (by rowₛ)
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, kpair0_sat_l hZF.1] at tr
    balance [tr.mp]
  have wc' : Wc_map_d A' Q' Z' e' := by
    transferₛ from wc via hσ
  refine_pack ⟨J', P', G', U', V', pool', indices', hU', hV', by chaseₛ,
    hσ.1.1.output_mem_of_pairMember he, ?_, ?_, shape', ?_, wc', ?_⟩
  · change Rd_fun_d .range F' F' F' U'
    transferₛ from (show Rd_fun_d .range F F F U from range) via hσ using [rd_graph_closed_l] reading rd_graph_sat_l
  · transferₛ from membership via hσ using [rd_graph_closed_l] reading rd_graph_sat_l
  · let φ := set! (x y G F v V K J B L κ ω) ⟪∀ r ∈ y, ∀ s ∈ y, ⌜rd_entry0_m⌝ₚ(r, s, x) ↔
    ⌜eb_link_m⌝ₚ(ω, κ, L, B, J, K, V, v, F, G, r, s)⟫
    have tr := smap_delta_l I hZF hω hX hY hm hn hσ φ
      (by closedₛ)
      (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (eb_link_delta_l ..))))
      { envₛ[Q, A, G, F, V, U, K, J, B, L, κ, ω] with free := fun _ => ω }
      { envₛ[Q', A', G', F', V', U', K', J', B', L', κ', ω] with free := fun _ => ω }
      (by rowₛ)
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
      rd_entry0_sat_l hZF.1, eb_link_sat_l hZF.1] at tr
    have read := tr.mp (fun u hu v hv => (edges u v).trans ⟨fun h => h.2.2, fun h => ⟨hu, hv, h⟩⟩)
    intro u v
    refine ⟨fun h => ?_, fun ⟨hu, hv, h⟩ => (read u hu v hv).mpr h⟩
    obtain_dep ⟨p, pair, hp⟩ := h
    obtain_dep ⟨a, ha, b, hb, pair'⟩ := shape' p hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨ha, hb, (read a ha b hb).mp ⟨p, pair, hp⟩⟩
  · -- 重复代表也完整反映成员关系；此条款随原求值图一起传输。
    let φ := set! (v y z u) ⟪∀ x ∈ u, ∀ w ∈ u, ∀ r ∈ y, ∀ s ∈ y, ⌜rd_entry0_m⌝ₚ(x, r, v) →
      ⌜rd_entry0_m⌝ₚ(w, s, v) → (⌜rd_entry0_m⌝ₚ(x, w, z) ↔ r ∈ s)⟫
    have tr := smap_delta_l I hZF hω hX hY hm hn hσ φ
      (by closedₛ)
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (rd_entry0_delta_l ..) (.mem ..))))))))
      { envₛ[e, Z, Q, A] with free := fun _ => A }
      { envₛ[e', Z', Q', A'] with free := fun _ => A' } (by rowₛ)
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff] at tr
    have read := tr.mp (fun u _ v _ x _ y _ => member u v x y)
    exact fun u v x y hu hv => read u (wc'.function.bound_l hu).1 v (wc'.function.bound_l hv).1
      x (wc'.function.bound_l hu).2 y (wc'.function.bound_l hv).2 hu hv

end YesMetaZFC.SetTheory.LargeCardinal
