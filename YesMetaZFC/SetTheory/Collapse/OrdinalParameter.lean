import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 序数和有限序数参数的坍塌

先由成员递归证明序数的坍塌值不超过原序数。有限参数若有坐标被压低，取
被压低的最大原坐标。它留在原参数与坍塌参数的对称差中，并压过反向的差。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theorem mc_value_ordinal_bound_l (K : M.Models KPi) {X a v : M.Domain}
    (oa : M.IsOrdinal a) (h : Mc_value_d X a v) : M.IsOrdinal v ∧ M.MemberSubset v a := by
  let k := (KPi.models_iff_l.mp K).1
  let ρ := mc_env_l X
  let φ : UnarySchema 1 := { code := closedₛ (.imp (KP.ord0_m .newest)
    (.forallE (.imp (mc_value_m (.bound 2) (.bound 1) .newest)
      (.conj (KP.ord0_m .newest) (Formula.subset .newest (.bound 1)))))) }
  have sat a : φ.denote ρ a ↔ M.IsOrdinal a → ∀ v, Mc_value_d X a v → M.IsOrdinal v ∧ M.MemberSubset v a := by
    simp only [φ, schema_read, Formula.satisfies_imp_iff, KP.ord0_sat_l k, Formula.satisfies_forall_iff,
      mc_value_sat_l k.1, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa v h
  intro b ih
  apply (sat b).mpr
  intro ob y hy
  have sub {z : M.Domain} (hz : M.mem z y) : M.IsOrdinal z ∧ M.mem z b := by
    obtain_dep ⟨c, cb, _, cz⟩ := (mc_value_equation_l K hy z).mp hz
    obtain ⟨oz, zc⟩ := (sat c).mp (ih c cb) (ob.mem cb) z cz
    exact ⟨oz, ordinal_down_l k oz ob zc cb⟩
  refine ⟨KP.ordinal_of_transitive_l k ?_ (fun z hz => (sub hz).1), fun z hz => (sub hz).2⟩
  intro z hz t ht
  obtain_dep ⟨c, cb, _, cz⟩ := (mc_value_equation_l K hy z).mp hz
  obtain_dep ⟨d, dc, dx, dt⟩ := (mc_value_equation_l K cz t).mp ht
  exact (mc_value_equation_l K hy t).mpr ⟨d, ob.transitive c cb d dc, dx, dt⟩

/-- 坍塌有限序数参数保留有限序数性，且降序字典序只会变小或保持原值。 -/
theorem Mc_iso_d.ordinal_parameter_l (Z : M.Models ZF) {ω X B F p u : M.Domain}
    (hw : M.IsOmega ω) (h : Mc_iso_d X B F) (tr : M.TransitiveSet B) (pu : Rd_entry_d p u F)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p) (ord : ∀ a, M.mem a p → M.IsOrdinal a) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω u ∧ (∀ x, M.mem x u → M.IsOrdinal x) ∧ (u = p ∨ Op_lt_d u p) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have uB := tr u (h.function.bound_l pu).2
  have origin x : M.mem x u ↔ ∃ a, M.mem a p ∧ Rd_entry_d a x F := by
    refine ⟨fun hx => ?_, fun ⟨a, ap, ax⟩ => (h.member a p x u ax pu).mp ap⟩
    obtain ⟨a, ax⟩ := h.onto x (uB x hx)
    exact ⟨a, (h.member a p x u ax pu).mpr hx, ax⟩
  have bound {a x} (ap : M.mem a p) (ax : Rd_entry_d a x F) :=
    mc_value_ordinal_bound_l K (ord a ap) (h.toMc_map_d.canonical_l K tr ax)
  have down {a x} (ap : M.mem a p) (ax : Rd_entry_d a x F) : x = a ∨ M.mem x a := by
    obtain ⟨ox, xa⟩ := bound ap ax
    rcases KP.ordinal_trichotomy_l k ox (ord a ap) with eq | lt | lt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d k a (xa a lt)).elim
  obtain_dep ⟨g, gB, read⟩ := ZF.exists_inverseBijectionWithPairs Z I (h.bijection_l k)
  obtain ⟨J, restrict⟩ := ZF.exists_restriction Z I g u
  have fn := restrict.isSetFunctionFromTo gB.1.1 uB
  have jp : M.IsSetInjectionFromTo I J u p := by
    refine ⟨⟨fn.1, fn.2.1, fun x hx => ?_⟩, fun x y z xz yz => ?_⟩
    · obtain_dep ⟨a, _, xa⟩ := fn.2.2 x hx
      have ax := (read x a).mp ((restrict.2 x a).mp xa).2
      exact ⟨a, (h.member a p x u ax pu).mpr hx, xa⟩
    · exact gB.1.2 x y z ((restrict.2 x z).mp xz).2 ((restrict.2 y z).mp yz).2
  obtain ⟨n, nw, l, nl⟩ := fin
  refine ⟨⟨n, nw, ZF.exists_compositionInjection Z I jp nl⟩, fun x hx => ?_, ?_⟩
  · obtain_dep ⟨a, ap, ax⟩ := (origin x).mp hx
    exact (bound ap ax).1
  · classical
    let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2))
      (.neg (Formula.extensionalEq (.bound 1) .newest))) }
    let η : Env M 1 := ⟨fun _ => F, fun _ => p⟩
    have sat a : φ.denote η a ↔ ∃ x, Rd_entry_d a x F ∧ a ≠ x := by
      simp only [φ, schema_read, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        rd_entry0_sat_l k.1, Formula.satisfies_extensionalEq_iff_eq k.1]
      rfl
    obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ η p
    have moved a := (hd a).trans (and_congr_right fun _ => sat a)
    by_cases ne : ∃ a, M.mem a D
    · have sub : M.MemberSubset D p := fun a ha => ((moved a).mp ha).1
      obtain_dep ⟨T, tt, pT⟩ := KPi.transitive_cover_l K p
      obtain_dep ⟨δ, od, hδ⟩ := KP.ordinal_part_l k tt
      obtain_dep ⟨b, bd, max⟩ := ZF.finite_max_l I Z hw od (ZF.finite_subset_l I Z ⟨n, nw, l, nl⟩ sub)
        (fun a ha => (hδ a).mpr ⟨tt p pT a (sub a ha), ord a (sub a ha)⟩) ne
      obtain_dep ⟨bp, w, bw, diff⟩ := (moved b).mp bd
      have bu : ¬ M.mem b u := by
        intro hu
        obtain_dep ⟨a, ap, ab⟩ := (origin b).mp hu
        rcases down ap ab with eq | lt
        · have bb : Rd_entry_d b b F := eq.symm ▸ ab
          exact diff (h.function.2.2 b (h.function.bound_l bw).1 b (h.function.bound_l bb).2 w (h.function.bound_l bw).2 bb bw)
        · have ad := (moved a).mpr ⟨ap, b, ab, fun eq => KP.mem_irrefl_d k b (eq ▸ lt)⟩
          rcases max a ad with ab' | eq
          · exact KP.mem_irrefl_d k b ((ord b bp).transitive a ab' b lt)
          · exact KP.mem_irrefl_d k b (eq ▸ lt)
      refine .inr ⟨b, bp, bu, fun x xu xp => ?_⟩
      obtain_dep ⟨a, ap, ax⟩ := (origin x).mp xu
      have ne' : x ≠ a := fun e => xp (e.symm ▸ ap)
      have ad := (moved a).mpr ⟨ap, x, ax, Ne.symm ne'⟩
      have xa := (down ap ax).resolve_left ne'
      exact (max a ad).elim (fun ab => (ord b bp).transitive a ab x xa) (fun eq => eq ▸ xa)
    · have sub : M.MemberSubset u p := by
        intro x hx
        obtain_dep ⟨a, ap, ax⟩ := (origin x).mp hx
        have eq : a = x := Classical.byContradiction fun d => ne ⟨a, (moved a).mpr ⟨ap, x, ax, d⟩⟩
        exact eq ▸ ap
      by_cases eq : u = p
      · exact .inl eq
      · obtain ⟨a, ap, au⟩ : ∃ a, M.mem a p ∧ ¬ M.mem a u := Classical.byContradiction fun no =>
          eq (Z.1.eq_of_same_members u p fun a => ⟨sub a, fun hp => Classical.byContradiction fun hu => no ⟨a, hp, hu⟩⟩)
        exact .inr ⟨a, ap, au, fun x xu xp => (xp (sub x xu)).elim⟩

end YesMetaZFC.SetTheory
