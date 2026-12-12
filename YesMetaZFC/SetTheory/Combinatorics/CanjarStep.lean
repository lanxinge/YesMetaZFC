import YesMetaZFC.SetTheory.Combinatorics.Dominating
import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth
import YesMetaZFC.SetTheory.Combinatorics.NextPoint

/-! # Canjar 构造的局部支配步骤 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_local_dom_d / ev_local_dom_m (ω B h g) in M using I :=
  ⟪∀ n ∈ ω, ∃ k ∈ B, n ∈ k ∧ ∀ x y,
    Formula.satisfies_orderedPairMem_iff(k, x, h) → Formula.satisfies_orderedPairMem_iff(k, y, g) → x ∈ y⟫

private set_predicate Ev_next_comp_d / ev_next_comp_m (ω p q) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(q, ω, ω) ∧ ∃ B h, OrderedPairConvention.Interpretation.satisfies_code_iff(p, B, h) ∧
    ∀ i x, Formula.satisfies_orderedPairMem_iff(i, x, q) ↔ ∃ j,
      Bg_next_d(B, i, j) ∧ Formula.satisfies_orderedPairMem_iff(j, x, h)⟫

/-- 复合族 h∘next_B 小于支配数。选一个严格递增的不被支配函数后，
    每个 B 中都有任意大的点使它严格超过指定的 h。 -/
theorem ev_canjar_step_l (Z : M.Models ZFC) {ω N d μ Bases H} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hd : Ev_d_d I ω N d)
    (μd : M.mem μ d) (μi : M.IsInfiniteCardinal I ω μ)
    (bs : M.CardinalLessOrEqual I Bases μ) (hs : M.CardinalLessOrEqual I H μ)
    (inf : ∀ B, M.mem B Bases → M.MemberSubset B ω ∧ ¬ Finite_d I ω B)
    (hn : M.MemberSubset H N) : ∃ g, M.mem g N ∧ Ev_incr_d I g ∧
      ∀ B, M.mem B Bases → ∀ f, M.mem f H → Ev_local_dom_d I ω B f g := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct h I Bases H
  let φ : BinarySchema 1 := {code := closedₛ (ev_next_comp_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat p q : φ.denote ρ p q ↔ Ev_next_comp_d I ω p q := readₛ ev_next_comp_sat_l I h.1 ..
  obtain ⟨_, f, hf, read⟩ := ZFC.collect_choice_l I Z φ ρ P (by
    intro p hp
    obtain ⟨B, hb, f, hf, code⟩ := (hP p).mp hp
    obtain ⟨t, ht, next⟩ := bg_next_function_l I h hw (inf B hb).1 (inf B hb).2
    obtain ⟨q, hq, comp⟩ := ZF.exists_compositionFunction h I ht ((hN f).mp (hn f hf))
    exact ⟨q, (sat p q).mpr ⟨hq, B, f, code, fun i x => (comp i x).trans ⟨fun ⟨_, j, ij, jx⟩ =>
      ⟨j, (next i j).mp ij, jx⟩, fun ⟨j, ij, jx⟩ => ⟨ht.input_mem_of_pairMember ((next i j).mpr ij), j, (next i j).mpr ij, jx⟩⟩⟩⟩)
  obtain ⟨Q, hQ⟩ := ZF.exists_range_of_setFunction h I hf.1 hf.2.1
  have fq : M.IsSetFunctionFromTo I f P Q := ⟨hf.1, hf.2.1, fun p hp =>
    (hf.2.2 p hp).imp fun q hq => ⟨(hQ q).mpr ⟨p, hq.2⟩, hq.2⟩⟩
  have comp {p q B v} (pq : M.PairMember I p q f) (code : I.Codes p B v) :
      ∀ i x, M.PairMember I i x q ↔ ∃ j, Bg_next_d B i j ∧ M.PairMember I j x v := by
    obtain ⟨_, B', v', hp, data⟩ := (sat p q).mp (read p q pq)
    obtain ⟨rfl, rfl⟩ := I.injective code hp
    exact data
  have qn q (hq : M.mem q Q) : M.mem q N := by
    obtain ⟨p, pq⟩ := (hQ q).mp hq
    exact (hN q).mpr ((sat p q).mp (read p q pq)).1
  have qs := ZF.ordinal_image_bound_l I h μi.1.1 (ZF.infinite_product_l I h hw μi bs hs hP) fq
    (fun q hq => ((hQ q).mp hq).imp fun p hp => ⟨fq.input_mem_of_pairMember hp, hp⟩)
  obtain ⟨w, wn, high⟩ := ev_not_dominating_l I hd μd qn qs
  obtain ⟨g, gf, inc, major⟩ := ev_major_l I Z hw ((hN w).mp wn)
  refine ⟨g, (hN g).mpr gf, inc, fun B hb v hv n nw => ?_⟩
  obtain ⟨p, code⟩ := I.total B v
  obtain ⟨q, hq, pq⟩ := fq.2.2 p ((hP p).mpr ⟨B, hb, v, hv, code⟩)
  obtain ⟨i, iw, hin, a, b, ia, ib, lt⟩ : ∃ i, M.mem i ω ∧ ¬ M.mem i n ∧ ∃ a b,
      M.PairMember I i a w ∧ M.PairMember I i b q ∧ M.mem b a := by
    apply Classical.byContradiction
    intro no
    apply high q hq
    refine ⟨n, nw, fun i iw hin a b ia ib => ?_⟩
    rcases o.compare_eq_l h.1 (((hN w).mp wn).output_mem_of_pairMember ia)
      (((hN q).mp (qn q hq)).output_mem_of_pairMember ib) with eq | lt | lt
    · exact Or.inr eq
    · exact Or.inl lt
    · exact (no ⟨i, iw, hin, a, b, ia, ib, lt⟩).elim
  obtain ⟨k, ik, kb⟩ := (comp pq code i b).mp ib
  have kw := (inf B hb).1 k ik.1
  have nk : M.mem n k := by
    rcases o.compare_eq_l h.1 nw iw with eq | lt | lt
    · exact eq.symm ▸ ik.2.1
    · exact (o.mem kw).transitive i ik.2.1 n lt
    · exact (hin lt).elim
  refine ⟨k, ik.1, nk, fun x y kx ky => ?_⟩
  obtain ⟨u, _, iu⟩ := gf.2.2 i iw
  have uy := inc i k u y ik.2.1 iu ky
  have ay : M.mem a y := (major i a u ia iu).elim
    (fun au => (o.mem (gf.output_mem_of_pairMember ky)).transitive u uy a au) (fun eq => eq.symm ▸ uy)
  have by' := (o.mem (gf.output_mem_of_pairMember ky)).transitive a ay b lt
  exact (((hN v).mp (hn v hv)).1.2 k b x kb kx) ▸ by'

end YesMetaZFC.SetTheory.Combinatorics
