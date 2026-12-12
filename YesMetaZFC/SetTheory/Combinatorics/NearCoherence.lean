import YesMetaZFC.SetTheory.Combinatorics.UltrafilterProjection

/-! # 近相干超滤子的共同有限对一推前 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_common_push_d / ev_common_push_m (ω U V f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, ω, ω) ∧ Fi_finite_to_one_d(ω, f) ∧
    ∃ Q, Fi_push_d(ω, f, U, Q) ∧ Fi_push_d(ω, f, V, Q)⟫

theorem ev_ultra_difference_l (h : M.Models ZF) {D U V} (hu : Maximal_d D U) (hv : Maximal_d D V)
    (ne : U ≠ V) : ∃ T, M.mem T U ∧ ¬ M.mem T V := by
  apply Classical.byContradiction
  intro hn
  have sub : M.MemberSubset U V := fun T ht => Classical.byContradiction (fun h => hn ⟨T, ht, h⟩)
  exact ne (h.1.eq_of_same_members U V (fun T => ⟨sub T, hu.2.2 V hv.1 hv.2.1 sub T⟩))

/-- 两张函数图在一个滤子成员上相等，则它们的推前相等。 -/
theorem ev_push_agree_l (h : M.Models ZF) {ω f g U V W A} (hu : IsFilter_d ω U)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (au : M.mem A U) (same : ∀ i, M.mem i A → ∀ j, M.PairMember I i j f ↔ M.PairMember I i j g)
    (vf : Fi_push_d I ω f U V) (wg : Fi_push_d I ω g U W) : V = W := by
  have sub {f g V W} (fn : M.IsSetFunctionFromTo I g ω ω) (a : Fi_push_d I ω f U V) (b : Fi_push_d I ω g U W)
      (eq : ∀ i, M.mem i A → ∀ j, M.PairMember I i j f → M.PairMember I i j g) : M.MemberSubset V W := by
    intro T tv
    obtain ⟨tw, B, bu, pre⟩ := (a T).mp tv
    obtain ⟨C, hC⟩ := fe_pull_exists_l I h fn T
    obtain ⟨D, du, db, da⟩ := hu.2.2.2 B A bu au
    have cd : M.MemberSubset C ω := fun i hi => ((hC i).mp hi).elim fun j ⟨_, ij⟩ => fn.input_mem_of_pairMember ij
    exact (b T).mpr ⟨tw, C, hu.2.2.1 D C du (fun i hi => (hC i).mpr
      (((pre i).mp (db i hi)).imp fun j ⟨jt, ij⟩ => ⟨jt, eq i (da i hi) j ij⟩)) cd, hC⟩
  exact h.1.eq_of_same_members V W (fun T => ⟨sub gf vf wg (fun i hi j => (same i hi j).mp) T,
    sub ff wg vf (fun i hi j => (same i hi j).mpr) T⟩)

private set_predicate Ev_paste_d / ev_paste_m (A B f g i j) in M using I :=
  ⟪(i ∈ A ∧ Formula.satisfies_orderedPairMem_iff(i, j, f)) ∨
    (i ∈ B ∧ Formula.satisfies_orderedPairMem_iff(i, j, g)) ∨
    (i ∉ A ∧ i ∉ B ∧ Formula.satisfies_extensionalEq_iff_eq(i, j))⟫

/-- 若两个有限对一函数给出同一推前，则可粘合成一个共同的有限对一函数。 -/
theorem ev_common_of_two_l (h : M.Models ZF) {ω P U V f g Q} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hu : Maximal_d ω U) (hv : Maximal_d ω V)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (ft : Fi_finite_to_one_d I ω f) (gt : Fi_finite_to_one_d I ω g)
    (fu : Fi_push_d I ω f U Q) (gv : Fi_push_d I ω g V Q) : ∃ t, Ev_common_push_d I ω U V t := by
  let K := ZF.modelsKP h
  classical
  by_cases eq : U = V
  · subst V
    exact ⟨f, ff, ft, Q, fu, fu⟩
  obtain ⟨A, au, av⟩ := ev_ultra_difference_l h hu hv eq
  obtain ⟨B, hB⟩ := KP.difference_exists_d K A ω
  have bv := (maximal_decides_d K hP hv (hu.1.1 A au) hB).resolve_left av
  have dis i (ia : M.mem i A) (ib : M.mem i B) : False := ((hB i).mp ib).2 ia
  let φ : BinarySchema 4 := {code := closedₛ (ev_paste_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => A, fun _ => A⟩ : Env M 1).push B |>.push f |>.push g
  have sat i j : φ.denote ρ i j ↔ Ev_paste_d I A B f g i j := readₛ ev_paste_sat_l I h.1 ..
  obtain ⟨t, tf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω) (by
    intro i iw
    by_cases ia : M.mem i A
    · exact (ff.2.2 i iw).imp fun j hj => (sat i j).mpr (Or.inl ⟨ia, hj.2⟩)
    · by_cases ib : M.mem i B
      · exact (gf.2.2 i iw).imp fun j hj => (sat i j).mpr (Or.inr (Or.inl ⟨ib, hj.2⟩))
      · exact ⟨i, (sat i i).mpr (Or.inr (Or.inr ⟨ia, ib, rfl⟩))⟩)
    (fun i _ j k ij ik => by
      rcases (sat i j).mp ij with ⟨ia, ij⟩ | ⟨ib, ij⟩ | ⟨ina, inb, rfl⟩ <;>
        rcases (sat i k).mp ik with ⟨ia', ik⟩ | ⟨ib', ik⟩ | ⟨ina', inb', rfl⟩
      · exact ff.1.2 i j k ij ik
      · exact (dis i ia ib').elim
      · exact (ina' ia).elim
      · exact (dis i ia' ib).elim
      · exact gf.1.2 i j k ij ik
      · exact (inb' ib).elim
      · exact (ina ia').elim
      · exact (inb ib').elim
      · rfl)
    (fun i j iw ij => ((sat i j).mp ij).elim (fun h => ff.output_mem_of_pairMember h.2) (fun h =>
      h.elim (fun h => gf.output_mem_of_pairMember h.2) (fun h => h.2.2 ▸ iw)))
  have finite : Fi_finite_to_one_d I ω t := by
    intro j T ht
    obtain ⟨S, hs⟩ := KP.exists_singleton K j
    obtain ⟨X, hx⟩ := fe_pull_exists_l I h ff S
    obtain ⟨Y, hy⟩ := fe_pull_exists_l I h gf S
    have cell {v F} (pre : Fe_pull_d I v S F) : Fi_fiber_d I v j F := fun x => (pre x).trans
      ⟨fun ⟨y, hy, xy⟩ => (hs y).mp hy ▸ xy, fun xj => ⟨j, (hs j).mpr rfl, xj⟩⟩
    obtain ⟨W, hw'⟩ := KP.exists_unionOfTwo K X Y
    obtain ⟨V, hV⟩ := KP.exists_insert K W j
    have vf := ZF.finite_insert_l I h hw (ZF.finite_union_l I h hw (ft j X (cell hx))
      (gt j Y (cell hy)) hw') hV
    exact ZF.finite_subset_l I h vf (fun x hx' => by
      rcases (sat x j).mp ((read x j).mp ((ht x).mp hx')).2 with ⟨_, xj⟩ | ⟨_, xj⟩ | ⟨_, _, eq⟩
      · exact (hV x).mpr (Or.inl ((hw' x).mpr (Or.inl ((cell hx x).mpr xj))))
      · exact (hV x).mpr (Or.inl ((hw' x).mpr (Or.inr ((cell hy x).mpr xj))))
      · exact (hV x).mpr (Or.inr eq))
  obtain ⟨Q₁, tq₁, _⟩ := fi_push_ultra_l I h tf hu
  obtain ⟨Q₂, tq₂, _⟩ := fi_push_ultra_l I h tf hv
  have fa i (ia : M.mem i A) j : M.PairMember I i j f ↔ M.PairMember I i j t := by
    refine ⟨fun ij => (read i j).mpr ⟨ff.input_mem_of_pairMember ij, (sat i j).mpr (Or.inl ⟨ia, ij⟩)⟩, ?_⟩
    intro ij
    exact ((sat i j).mp ((read i j).mp ij).2).elim And.right (fun h =>
      (h.elim (fun h => dis i ia h.1) (fun h => h.1 ia)).elim)
  have gb i (ib : M.mem i B) j : M.PairMember I i j g ↔ M.PairMember I i j t := by
    refine ⟨fun ij => (read i j).mpr ⟨gf.input_mem_of_pairMember ij, (sat i j).mpr (Or.inr (Or.inl ⟨ib, ij⟩))⟩, ?_⟩
    intro ij
    exact ((sat i j).mp ((read i j).mp ij).2).elim (fun h => (dis i h.1 ib).elim) (fun h =>
      h.elim And.right (fun h => (h.2.1 ib).elim))
  have q₁ := ev_push_agree_l I h hu.1 ff tf au fa fu tq₁
  have q₂ := ev_push_agree_l I h hv.1 gf tf bv gb gv tq₂
  exact ⟨t, tf, finite, Q, q₁.symm ▸ tq₁, q₂.symm ▸ tq₂⟩

/-- 投影不相交时，可在两个超滤子内分别取出没有共同像值的集合。 -/
theorem ev_push_separate_l (h : M.Models ZF) {ω P U V f g Q R} (hP : M.IsPowerSetOf P ω)
    (fq : Fi_push_d I ω f U Q) (gr : Fi_push_d I ω g V R)
    (hq : Maximal_d ω Q) (hr : Maximal_d ω R) (ne : Q ≠ R)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω) :
    ∃ A B, M.mem A U ∧ M.mem B V ∧ ∀ x y j, M.mem x A → M.mem y B →
      M.PairMember I x j f → M.PairMember I y j g → False := by
  let K := ZF.modelsKP h
  obtain ⟨T, tq, nr⟩ := ev_ultra_difference_l h hq hr ne
  obtain ⟨C, hc⟩ := KP.difference_exists_d K T ω
  have cr := (maximal_decides_d K hP hr (hq.1.1 T tq) hc).resolve_left nr
  obtain ⟨_, A, au, pre⟩ := (fq T).mp tq
  obtain ⟨_, B, bv, pre'⟩ := (gr C).mp cr
  refine ⟨A, B, au, bv, fun x y j xa yb xj yj => ?_⟩
  obtain ⟨k, kt, xk⟩ := (pre x).mp xa
  obtain ⟨l, lc, yl⟩ := (pre' y).mp yb
  exact ((hc l).mp lc).2 ((ff.1.2 x k j xk xj).trans (gf.1.2 y j l yj yl) ▸ kt)

end YesMetaZFC.SetTheory.Combinatorics
