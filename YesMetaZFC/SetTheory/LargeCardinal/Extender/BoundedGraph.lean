import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.WellFounded

/-! # 有界共同支撑关系就是原极限关系的逆像

从原直接极限的共同后继读取测度一约束；反向实际拉回两函数并使用同分量
原子方程。比较的始终是原 `Ep_repr_d` 给出的同一批商元素。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem eb_edge_iff_l {ω κ K L X R₀ R F J O Z A p T S q C W B V R' a f b g D Q E H : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R₀) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d I ω κ L X R F J O Z A p T S) (limit : Di_limit_d A p T S q C W)
    (hB : M.MemberSubset B X) (measures : ∀ a U, Rd_entry_d a U F → M.mem U V)
    (relation : ∀ x y, M.mem x B → M.mem y B → (Rd_entry_d x y R' ↔ Rd_entry_d x y R))
    (ff : Fn0_d D B f) (gg : Fn0_d Q B g) (fv : Ep_repr_d q a f E) (gv : Ep_repr_d q b g H) :
    Eb_edge_d ω κ L B J K V R' F a f b g ↔ Rd_entry_d E H W := by
  obtain_dep ⟨hfX, m, hm, ha, D', hd, hf⟩ := fv.source_l hZF family system limit
  obtain_dep ⟨hgX, n, hn, hb, Q', hq, hg⟩ := gv.source_l hZF family system limit
  have ed := hf.domain_eq_l hZF.1 ff
  have eq := hg.domain_eq_l hZF.1 gg
  subst D' Q'
  constructor
  · rintro ⟨c, hcJ, U, _, hcU, P, hPU, m', _, n', _, l, hl, r, _, t, _, hr, ht, hc, hca, hcb, point⟩
    have em := hca.1.domain_eq_l hZF.1 ha
    have en := hcb.1.domain_eq_l hZF.1 hb
    subst m' n'
    obtain_dep ⟨Y, _, hy⟩ := source.space_l hZF hl
    obtain_dep ⟨f', _, _, pf, fv'⟩ := ep_repr_reindex_l hZF source family system limit hm hl hr hcJ hc hca hd hy hfX hf fv
    obtain_dep ⟨g', _, _, pg, gv'⟩ := ep_repr_reindex_l hZF source family system limit hn hl ht hcJ hc hcb hq hy hgX hg gv
    have ultra := family.at_l hZF.1 hcU hc hy
    apply (ep_repr_atoms_l hZF family system limit hcU fv' gv').2.mpr
    refine ⟨P, hPU, fun s hs => ?_⟩
    obtain_dep ⟨u, _, v, _, x, hx, y, hyB, ru, tv, ux, vy, xy⟩ := point s hs
    have sf := (hy s).mp (ultra.base.bounds P hPU s hs)
    exact_pack ⟨x, hB x hx, y, hB y hyB,
      (pf.2.2 s u sf ru x).mpr ux, (pg.2.2 s v sf tv y).mpr vy, (relation x y hx hyB).mp xy⟩
  · intro edge
    obtain_dep ⟨u, B₀, hu, hfB, huE⟩ := fv
    obtain_dep ⟨v, B₁, hv, hgB, hvH⟩ := gv
    obtain_dep ⟨c, w, z, hwc, hzc, huw, hvz, hwz⟩ := (limit.relation u v E H huE hvH).mp edge
    obtain_dep ⟨P, U, hcU, hPU, m', n', l, r, t, f', g', hr, ht, hc, hca, hcb, pf, pg, point⟩ :=
      ee_common_edge_l hZF family system hu hv hfB hgB hwc hzc huw hvz hwz
    have em := hca.1.domain_eq_l hZF.1 ha
    have en := hcb.1.domain_eq_l hZF.1 hb
    subst m' n'
    have hcJ := (system.projection.bound_l hwc).2
    obtain_dep ⟨l', hl, hc', _⟩ := (system.indices c).mp hcJ
    have el := hc'.domain_eq_l hZF.1 hc
    subst l'
    have rk := ((source.finite_l (ZF.modelsKP hZF)) r).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP hZF)
      (hr.mono_target_l fun i hi => source.below i (source.omega.transitive (ZF.modelsKP hZF) l hl i hi))⟩
    have tk := ((source.finite_l (ZF.modelsKP hZF)) t).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP hZF)
      (ht.mono_target_l fun i hi => source.below i (source.omega.transitive (ZF.modelsKP hZF) l hl i hi))⟩
    obtain_dep ⟨Y, _, hy⟩ := source.space_l hZF hl
    have ultra := family.at_l hZF.1 hcU hc hy
    refine_pack ⟨c, hcJ, U, measures c U hcU, hcU, P, hPU, m, hm, n, hn, l, hl, r, rk, t, tk, hr, ht, hc, hca, hcb, fun s hs => ?_⟩
    have sf := (hy s).mp (ultra.base.bounds P hPU s hs)
    obtain_dep ⟨u, ru⟩ := cp0_exists_l (ZF.modelsKP hZF) hr sf
    obtain_dep ⟨v, tv⟩ := cp0_exists_l (ZF.modelsKP hZF) ht sf
    obtain_dep ⟨x, _, y, _, sx, sy, xy⟩ := point s hs
    have ux := (pf.2.2 s u sf ru x).mp sx
    have vy := (pg.2.2 s v sf tv y).mp sy
    have hx := (ff.bound_l ux).2
    have hyB := (gg.bound_l vy).2
    exact_pack ⟨u, ((source.finite_l (ZF.modelsKP hZF)) u).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP hZF) ru.1⟩,
      v, ((source.finite_l (ZF.modelsKP hZF)) v).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP hZF) tv.1⟩,
      x, hx, y, hyB, ru, tv, ux, vy, (relation x y hx hyB).mpr xy⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 有界代表关系的源内图与原极限投影

图由已有源内界中的分离构造，投影由原商元素的唯一性构造。
所得关系逐对等于原极限关系的逆像，供枝反射回收同一超幂的下降链。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Eb_pool_d.relation_l {ω κ K X R₀ L B J P G A F R : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R₀) (pool : Eb_pool_d ω κ L X B J K P G A)
    (hL : M.mem L X) (hB : M.mem B X) (hF : M.mem F X) (hR : M.mem R X) : ∃ V Q,
      M.mem V X ∧ M.mem Q X ∧ M.IsRangeOf I V F ∧ M.IsSetRelationOn I Q A ∧
      ∀ u v, Rd_entry_d u v Q ↔ M.mem u A ∧ M.mem v A ∧ Eb_link_d ω κ L B J K V R F G u v := by
  obtain_dep ⟨c, code⟩ := source.code
  obtain_dep ⟨V, hV, range⟩ := sc_range_source_l hZF source.omega source.transitive code source.theory hF
  let ρ : Env M 10 := ⟨Fin.cases G (Fin.cases F (Fin.cases R (Fin.cases V (Fin.cases K
    (Fin.cases J (Fin.cases B (Fin.cases L (Fin.cases κ (fun _ => ω))))))))), fun _ => ω⟩
  let φ : BinarySchema 10 := {
    code := closedₛ eb_link_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Q, hQ, graph, spec⟩ := sc_relation_source_l hZF source.omega source.transitive code source.theory φ (by
    simp only [schema_read, φ]
    exact eb_link_delta_l ..) ρ
    (Fin.cases pool.functions (Fin.cases hF (Fin.cases hR (Fin.cases hV (Fin.cases source.finite.mem_l
      (Fin.cases pool.indices (Fin.cases hB (Fin.cases hL (Fin.cases source.cardinal_mem (fun _ => source.omega_mem)))))))))) pool.carrier pool.carrier
  exact_pack ⟨V, Q, hV, hQ, range, ⟨graph, fun u v h => ⟨((spec u v).mp h).1, ((spec u v).mp h).2.1⟩⟩,
    fun u v => (spec u v).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ eb_link_sat_l hZF.1 ..)⟩

set_predicate Eb_value_d / eb_value_m (q u E) in M :=
  ⟪∃ a f, eb_pair(u, a, f) ∧ Ep_repr_d(q, a, f, E)⟫

theorem eb_projection_l {ω κ K X R₀ R L F J O Z A p T S q C W B D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R₀) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d I ω κ L X R F J O Z A p T S) (limit : Di_limit_d A p T S q C W)
    (hB : M.MemberSubset B X) (nodes : ∀ u, M.mem u D → Eb_node_d ω κ L K B J X X u) : ∃ e, Fn0_d D C e ∧
      ∀ u E, Rd_entry_d u E e ↔ M.mem u D ∧ Eb_value_d q u E := by
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  let φ : BinarySchema 1 := { code := closedₛ eb_value_m (.bound 2) (.bound 1) .newest }
  have sat u E : φ.denote ρ u E ↔ Eb_value_d q u E := readₛ eb_value_sat_l hZF.1 ..
  have total u (hu : M.mem u D) : ∃ E, φ.denote ρ u E := by
    obtain_dep ⟨a, ha, f, hf, pair, n, hn, Y, _, hna, space, fn⟩ := nodes u hu
    obtain_dep ⟨E, _, value⟩ := ep_repr_exists_l hZF family system limit ha hna
      ((eb_space_iff_l (ZF.modelsKP hZF) (source.finite_l (ZF.modelsKP hZF)) hn).mp space) hf (fn.mono_target_l hB)
    exact ⟨E, (sat u E).mpr ⟨a, f, pair, value⟩⟩
  have unique u (_ : M.mem u D) E H (he : φ.denote ρ u E) (hh : φ.denote ρ u H) : E = H := by
    obtain_dep ⟨a, f, pair, fv⟩ := (sat u E).mp he
    obtain_dep ⟨b, g, pair', gv⟩ := (sat u H).mp hh
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    obtain_dep ⟨_, n, hn, ha, Y, hy, fn⟩ := fv.source_l hZF family system limit
    obtain_dep ⟨U, haU⟩ := family.total n a hn ha
    exact (ep_repr_atoms_l hZF family system limit haU fv gv).1.mpr (rp_eq_refl_l (family.at_l hZF.1 haU ha hy).base fn)
  have bounded u E (_ : M.mem u D) (he : φ.denote ρ u E) : M.mem E C := by
    obtain_dep ⟨_, _, _, v, _, _, _, hvE⟩ := (sat u E).mp he
    exact (limit.projection.bound_l hvE).2
  obtain_dep ⟨e, he, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ total unique bounded
  exact ⟨e, fn0_of_function_l (ZF.modelsKP hZF) he, fun u E => (spec u E).trans (and_congr_right fun _ => sat u E)⟩

/-- 给定实际节点池的投影覆盖全部 B 值代表，并精确读取原极限关系。 -/
theorem Eb_pool_d.projection_l {ω κ K X R₀ R L F J O Z A p T S q C W B R' P G D V Q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R₀) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d I ω κ L X R F J O Z A p T S) (limit : Di_limit_d A p T S q C W)
    (pool : Eb_pool_d ω κ L X B J K P G D) (hB : M.MemberSubset B X)
    (range : M.IsRangeOf I V F) (relation : ∀ x y, M.mem x B → M.mem y B → (Rd_entry_d x y R' ↔ Rd_entry_d x y R))
    (edges : ∀ u v, Rd_entry_d u v Q ↔ M.mem u D ∧ M.mem v D ∧ Eb_link_d ω κ L B J K V R' F G u v) :
    ∃ e, Fn0_d D C e ∧ (∀ u E, Rd_entry_d u E e ↔ M.mem u D ∧ Eb_value_d q u E) ∧
      (∀ u v E H, Rd_entry_d u E e → Rd_entry_d v H e → (Rd_entry_d u v Q ↔ Rd_entry_d E H W)) ∧
      ∀ n a Y f E, M.mem n ω → M.mem a J → Fn0_d n L a → Ep_space_d κ n Y → M.mem f X → Fn0_d Y B f →
        Ep_repr_d q a f E → ∃ u, M.mem u D ∧ Rd_entry_d u E e := by
  obtain_dep ⟨e, he, values⟩ := eb_projection_l hZF source family system limit hB (fun u hu => by
    obtain_dep ⟨n, a, D', f, hn, ha, fn, space, hf, ff, pair⟩ := pool.read_l (ZF.modelsKP hZF) (source.finite_l (ZF.modelsKP hZF)) hu
    exact_pack ⟨a, ha, f, hf, pair, n, hn, D', source.space_mem_l hZF hn space, fn,
      (eb_space_iff_l (ZF.modelsKP hZF) (source.finite_l (ZF.modelsKP hZF)) hn).mpr space, ff⟩)
  refine ⟨e, he, values, ?_, ?_⟩
  · intro u v E H hu hv
    obtain_dep ⟨hud, a', f', up', fv⟩ := (values u E).mp hu
    obtain_dep ⟨hvd, b', g', vp', gv⟩ := (values v H).mp hv
    obtain_dep ⟨a, ha, f, hf, up, _, _, Y, _, _, _, ff⟩ := (pool.nodes u).mp hud
    obtain_dep ⟨b, hb, g, hg, vp, _, _, Y', _, _, _, gg⟩ := (pool.nodes v).mp hvd
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M up up'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M vp vp'
    have link : Eb_link_d ω κ L B J K V R' F G u v ↔ Eb_edge_d ω κ L B J K V R' F a f b g := by
      refine ⟨?_, fun h => ⟨a, ha, f, hf, b, hb, g, hg, up, vp, h⟩⟩
      rintro ⟨a', _, f', _, b', _, g', _, up', vp', h⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M up up'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M vp vp'
      exact h
    exact (edges u v).trans ((Iff.intro (And.right ∘ And.right) (fun h => ⟨hud, hvd, h⟩)).trans
      (link.trans (eb_edge_iff_l hZF source family system limit hB
        (fun a U h => (range U).mpr ⟨a, h⟩) relation ff gg fv gv)))
  · intro n a Y f E hn ha hna space hf fn value
    obtain_dep ⟨u, hu⟩ := (I).total a f
    have hd := pool.node_l (ZF.modelsKP hZF) (source.finite_l (ZF.modelsKP hZF)) hn ha hna space (source.space_mem_l hZF hn space) hf fn hu
    exact ⟨u, hd, (values u E).mpr ⟨hd, a, f, hu, value⟩⟩

/-- 分离构造源内有界代表图，再使用它在同一极限中的原投影。 -/
theorem eb_graph_l {ω κ K X R₀ R L F J O Z A p T S q C W B R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R₀) (power : Sc_power_d X) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d I ω κ L X R F J O Z A p T S) (limit : Di_limit_d A p T S q C W)
    (hL : M.mem L X) (hF : M.mem F X) (hB : M.mem B X) (hR : M.mem R' X)
    (relation : ∀ x y, M.mem x B → M.mem y B → (Rd_entry_d x y R' ↔ Rd_entry_d x y R)) :
    ∃ P G D V Q e, Eb_pool_d ω κ L X B J K P G D ∧ M.mem V X ∧ M.mem Q X ∧ M.IsRangeOf I V F ∧
      M.IsSetRelationOn I Q D ∧ Fn0_d D C e ∧ (∀ u E, Rd_entry_d u E e ↔ M.mem u D ∧ Eb_value_d q u E) ∧
      (∀ u v, Rd_entry_d u v Q ↔ M.mem u D ∧ M.mem v D ∧ Eb_link_d ω κ L B J K V R' F G u v) ∧
      (∀ u v E H, Rd_entry_d u E e → Rd_entry_d v H e → (Rd_entry_d u v Q ↔ Rd_entry_d E H W)) ∧
      ∀ n a Y f E, M.mem n ω → M.mem a J → Fn0_d n L a → Ep_space_d κ n Y → M.mem f X → Fn0_d Y B f →
        Ep_repr_d q a f E → ∃ u, M.mem u D ∧ Rd_entry_d u E e := by
  obtain_dep ⟨P, G, D, pool⟩ := eb_pool_l hZF source power hL hB system.indices
  obtain_dep ⟨V, Q, hV, hQ, range, graph, edges⟩ := pool.relation_l hZF source hL hB hF hR
  obtain_dep ⟨e, he, values, reads, covers⟩ := pool.projection_l hZF source family system limit (source.transitive B hB) range relation edges
  exact_pack ⟨P, G, D, V, Q, e, pool, hV, hQ, range, graph, he, values, edges, reads, covers⟩

end YesMetaZFC.SetTheory.LargeCardinal
