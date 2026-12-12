import YesMetaZFC.SetTheory.FinitaryDirected
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 递归闭包的内部有限推导

给每个值标上第一次出现的阶段。具有推导的有限节点集对并封闭，因而一条
内部有限实参列可以共用一份推导。新节点的所有依赖都出现在严格较早的阶段。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fc_local_d / fc_local_m (ω T K E f i x q) in M using I :=
  ⟪∃ n s t, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, E) ∧ t ∈ T ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, t, s) ∧
    Formula.satisfies_orderedPairMem_iff(q, x, K) ∧
    (∀ j y, Formula.satisfies_orderedPairMem_iff(j, y, s) → ∃ l ∈ i, Formula.satisfies_orderedPairMem_iff(y, l, f))⟫

set_predicate Fc_rows_d / fc_rows_m (ω T K A E f) in M using I :=
  ⟪∀ x ∈ E, x ∈ A ∨ ∃ i q, Formula.satisfies_orderedPairMem_iff(x, i, f) ∧ Fc_local_d(ω, T, K, E, f, i, x, q)⟫

private theorem fc_local_mono_l {ω T K E U f i x q : M.Domain}
    (h : M.MemberSubset E U) (p : Fc_local_d I ω T K E f i x q) : Fc_local_d I ω T K U f i x q := by
  obtain_dep ⟨n, s, t, nw, fn, ht, tag, val, lower⟩ := p
  exact ⟨n, s, t, nw, fn.mono_target_l I h, ht, tag, val, lower⟩

private set_predicate Fc_seen_d / fc_seen_m (Q i x) in M using I :=
  ⟪∃ B, Formula.satisfies_orderedPairMem_iff(i, B, Q) ∧ x ∈ B⟫

private set_predicate Fc_first_d / fc_first_m (ω Q x i) in M using I :=
  ⟪i ∈ ω ∧ Fc_seen_d(Q, i, x) ∧ ∀ j ∈ i, ¬ Fc_seen_d(Q, j, x)⟫

private theorem fc_first_exists_l (Z : M.Models ZF) {ω P Q H : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I Q ω P) (hH : Cc_union_d I Q H) :
    ∃ f, M.IsSetFunctionFromTo I f H ω ∧
      ∀ x i, M.PairMember I x i f ↔ M.mem x H ∧ Fc_first_d I ω Q x i := by
  let ρ : Env M 2 := ⟨Fin.cases Q (fun _ => ω), fun _ => Q⟩
  let φ : BinarySchema 2 := {code := closedₛ fc_first_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat x i : φ.denote ρ x i ↔ Fc_first_d I ω Q x i := readₛ fc_first_sat_l I ..
  refine ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := H) (target := ω) ?_ ?_ ?_ |>.imp
    (fun f hf => ⟨hf.1, fun x i => (hf.2 x i).trans (and_congr_right fun _ => sat x i)⟩)
  · intro x hx
    obtain_dep ⟨i, B, qi, xB⟩ := (hH x).mp hx
    let η : Env M 2 := ⟨Fin.cases x (fun _ => Q), fun _ => Q⟩
    let ψ : UnarySchema 2 := {code := closedₛ fc_seen_m (𝒞 := 𝒞) (.bound 2) .newest (.bound 1)}
    have seen j : ψ.denote η j ↔ Fc_seen_d I Q j x := readₛ fc_seen_sat_l I ..
    obtain_dep ⟨j, _, hj, low⟩ := ZF.ordinal_min_l Z ψ η
      (hw.members_areOrdinals (ZF.modelsKP Z) i (fn.input_mem_of_pairMember qi)) ((seen i).mpr ⟨B, qi, xB⟩)
    have hit := (seen j).mp hj
    exact ⟨j, (sat x j).mpr ⟨hit.elim (fun _ h => fn.input_mem_of_pairMember h.1), hit,
      fun l lj bad => low l lj ((seen l).mpr bad)⟩⟩
  · intro x _ i j hi hj
    obtain ⟨iw, xi, low⟩ := (sat x i).mp hi
    obtain ⟨jw, xj, low'⟩ := (sat x j).mp hj
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with eq | lt | lt
    · exact eq
    · exact (low' i lt xi).elim
    · exact (low j lt xj).elim
  · exact fun x i _ h => ((sat x i).mp h).1

/-- 每个 ω 步闭包元素都有实际的有限推导。每一条依赖边严格降低阶段。 -/
theorem ZF.fc_chain_proof_l (Z : M.Models ZF) {ω P Q H T K A : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I Q ω P)
    (zero : ∀ z, (∀ x, ¬ M.mem x z) → M.PairMember I z A Q)
    (step : ∀ i j B C, M.SuccessorOf j i → M.PairMember I i B Q → M.PairMember I j C Q → Fc_step_d I ω T K B C)
    (hH : Cc_union_d I Q H) :
    ∀ x, M.mem x H → ∃ E f, Finite_d I ω E ∧ M.MemberSubset E H ∧ M.mem x E ∧
      M.IsSetFunctionFromTo I f E ω ∧ Fc_rows_d I ω T K A E f := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨f, ff, rank⟩ := fc_first_exists_l I Z hw fn hH
  obtain_dep ⟨P', hP⟩ := ZF.exists_powerSet Z H
  let ρ : Env M 5 := ⟨fun j => [f, A, K, T, ω].get j, fun _ => H⟩
  let φ : UnarySchema 5 := {code := closedₛ (.conj (finite_m 𝒞 (.bound 5) .newest)
    (fc_rows_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)))}
  have sat E : φ.denote ρ E ↔ Finite_d I ω E ∧ Fc_rows_d I ω T K A E f := by
    simp only [φ, schema_read, Formula.satisfies_conj_iff, finite_sat_l I Z.1, fc_rows_sat_l I Z.1]; rfl
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d Z φ ρ P'
  have proof E : M.mem E F ↔ M.MemberSubset E H ∧ Finite_d I ω E ∧ Fc_rows_d I ω T K A E f :=
    (hF E).trans (and_congr (hP E) (sat E))
  obtain_dep ⟨z, hz, zw⟩ := hw.1.1
  have zF := (proof z).mpr ⟨(fun x hx => (hz x hx).elim), ZF.finite_empty_l I Z hw hz, fun x hx => (hz x hx).elim⟩
  obtain_dep ⟨V, hV⟩ := KP.exists_union k F
  have directed B C (hB : M.mem B F) (hC : M.mem C F) :
      ∃ D, M.mem D F ∧ M.MemberSubset B D ∧ M.MemberSubset C D := by
    obtain_dep ⟨D, union⟩ := KP.exists_unionOfTwo k B C
    have bD : M.MemberSubset B D := fun x hx => (union x).mpr (.inl hx)
    have cD : M.MemberSubset C D := fun x hx => (union x).mpr (.inr hx)
    obtain ⟨bH, fb, rb⟩ := (proof B).mp hB
    obtain ⟨cH, fc, rc⟩ := (proof C).mp hC
    have lift {E} (h : M.MemberSubset E D) (r : Fc_rows_d I ω T K A E f) x (hx : M.mem x E) :
        M.mem x A ∨ ∃ i q, M.PairMember I x i f ∧ Fc_local_d I ω T K D f i x q :=
      (r x hx).imp_right (fun ⟨i, q, xi, row⟩ => ⟨i, q, xi, fc_local_mono_l I h row⟩)
    exact ⟨D, (proof D).mpr ⟨fun x hx => ((union x).mp hx).elim (bH x) (cH x),
      ZF.finite_union_l I Z hw fb fc union,
      fun x hx => ((union x).mp hx).elim (lift bD rb x) (lift cD rc x)⟩, bD, cD⟩
  have inc := ZF.cc_increasing_of_successor_l I Z hw fn
    (fun i j B C ij bi cj x hx => (step i j B C ij bi cj x).mpr (.inl hx))
  have le_rank {x r i B} (xr : M.PairMember I x r f) (iB : M.PairMember I i B Q) (xB : M.mem x B) :
      r = i ∨ M.mem r i := by
    rcases ow.compare_eq_l Z.1 (ff.output_mem_of_pairMember xr) (fn.input_mem_of_pairMember iB) with eq | lt | lt
    · exact .inl eq
    · exact .inr lt
    · exact (((rank x r).mp xr).2.2.2 i lt ⟨B, iB, xB⟩).elim
  let η : Env M 2 := ⟨Fin.cases V (fun _ => Q), fun _ => V⟩
  let ψ : UnarySchema 2 := {code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
    (Formula.subset .newest (.bound 2))) }
  have sat' i : ψ.denote η i ↔ ∀ B, M.PairMember I i B Q → M.MemberSubset B V := by
    simp only [ψ, schema_read, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_subset_iff]; rfl
  have all : ∀ i, M.mem i ω → ∀ B, M.PairMember I i B Q → M.MemberSubset B V := by
    apply hw.induction (fun i => ∀ B, M.PairMember I i B Q → M.MemberSubset B V)
    · obtain_dep ⟨U, hU⟩ := ZF.separation_exists_d Z ψ η ω
      exact ⟨U, fun i => (hU i).trans (and_congr_right fun _ => sat' i)⟩
    · intro e he B eB x xB
      have eA := zero e he
      have xA := fn.1.2 e B A eB eA ▸ xB
      obtain_dep ⟨E, hx⟩ := KP.exists_singleton k x
      have ins y := (hx y).trans (or_iff_right (he y)).symm
      exact (hV x).mpr ⟨E, (proof E).mpr ⟨(fun y hy => ((hx y).mp hy).symm ▸ (hH x).mpr ⟨e, B, eB, xB⟩),
        ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw he) ins,
        (fun y hy => .inl (((hx y).mp hy).symm ▸ xA))⟩, (hx x).mpr rfl⟩
    · intro i iw ih j ji C jC x xC
      obtain_dep ⟨B, _, iB⟩ := fn.2.2 i iw
      by_cases xB : M.mem x B
      · balance [ih]
      · obtain_dep ⟨n, s, t, q, nw, fs, ht, tag, qx⟩ := (((step i j B C ji iB jC x).mp xC).resolve_left xB)
        have xH := (hH x).mpr ⟨j, C, jC, xC⟩
        obtain_dep ⟨r, _, xr⟩ := ff.2.2 x xH
        have ex : r = j := by
          rcases le_rank xr jC xC with eq | rj
          · exact eq
          · obtain_dep ⟨D, rD, xD⟩ := ((rank x r).mp xr).2.2.1
            rcases (ji r).mp rj with ri | eq
            · exact (xB (inc r i D B ri rD iB x xD)).elim
            · exact (xB (fn.1.2 i D B (Z.1.eq_of_same_members r i eq ▸ rD) iB ▸ xD)).elim
        subst r
        obtain_dep ⟨D, dF, ds⟩ := ZF.fc_directed_fseq_l I Z hw ⟨z, zF⟩ hV directed n nw s
          (fs.mono_target_l I (ih B iB))
        obtain ⟨dH, fd, rd⟩ := (proof D).mp dF
        obtain_dep ⟨E, ins⟩ := KP.exists_insert k D x
        have de : M.MemberSubset D E := fun y hy => (ins y).mpr (.inl hy)
        have row : Fc_local_d I ω T K E f j x q := ⟨n, s, t, nw, ds.mono_target_l I de, ht, tag, qx,
          fun l y ly => by
            have yB := fs.output_mem_of_pairMember ly
            obtain_dep ⟨r, _, yr⟩ := ff.2.2 y ((hH y).mpr ⟨i, B, iB, yB⟩)
            refine ⟨r, (ji r).mpr ?_, yr⟩
            exact (le_rank yr iB yB).elim (fun e => .inr (fun z => e ▸ Iff.rfl)) Or.inl⟩
        have re : Fc_rows_d I ω T K A E f := fun y hy => by
          rcases (ins y).mp hy with hy | rfl
          · exact (rd y hy).imp_right (fun ⟨i, q, yr, h⟩ => ⟨i, q, yr, fc_local_mono_l I de h⟩)
          · exact .inr ⟨j, q, xr, row⟩
        exact (hV x).mpr ⟨E, (proof E).mpr
          ⟨fun y hy => ((ins y).mp hy).elim (dH y) (fun e => e.symm ▸ xH), ZF.finite_insert_l I Z hw fd ins, re⟩,
          (ins x).mpr (.inr rfl)⟩
  intro x xH
  obtain_dep ⟨i, D, iD, xD⟩ := (hH x).mp xH
  obtain_dep ⟨E, eF, xE⟩ := (hV x).mp (all i (fn.input_mem_of_pairMember iD) D iD x xD)
  obtain ⟨eH, fe, re⟩ := (proof E).mp eF
  obtain_dep ⟨g, hg⟩ := ZF.exists_restriction Z I f E
  refine ⟨E, g, fe, eH, xE, hg.isSetFunctionFromTo ff eH, fun y hy => (re y hy).imp_right ?_⟩
  rintro ⟨j, q, yj, row⟩
  obtain_dep ⟨n, s, t, nw, fs, ht, tag, qy, low⟩ := row
  exact ⟨j, q, (hg.2 y j).mpr ⟨hy, yj⟩, n, s, t, nw, fs, ht, tag, qy, fun i u iu =>
    (low i u iu).imp fun l h => ⟨h.1, (hg.2 u l).mpr ⟨fs.output_mem_of_pairMember iu, h.2⟩⟩⟩

private set_predicate Fc_rows_below_d / fc_rows_below_m (E f B i) in M using I :=
  ⟪∀ x ∈ E, ∀ j ∈ i, Formula.satisfies_orderedPairMem_iff(x, j, f) → x ∈ B⟫

/-- 严格降阶段的推导只产生闭集中的值。 -/
theorem ZF.fc_rows_sound_l (Z : M.Models ZF) {ω T K A E f B : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I f E ω) (rows : Fc_rows_d I ω T K A E f)
    (sub : M.MemberSubset A B) (closed : Fc_closed_d I ω T K B) : M.MemberSubset E B := by
  let η : Env M 3 := ⟨Fin.cases B (Fin.cases f (fun _ => E)), fun _ => B⟩
  let φ : UnarySchema 3 := {code := closedₛ .neg (fc_rows_below_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ ¬ Fc_rows_below_d I E f B i := by
    simp only [φ, schema_read, Formula.satisfies_neg_iff, fc_rows_below_sat_l I]; rfl
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ η ω
  have all : Fc_rows_below_d I E f B ω := by
    apply (hw.isOrdinal (ZF.modelsKP Z)).induction (Fc_rows_below_d I E f B)
      ⟨D, fun i => (hd i).trans (and_congr_right fun _ => sat i)⟩
    intro i _ ih x xE j ji xj
    rcases rows x xE with h | ⟨l, q, xl, r⟩
    · exact sub x h
    · have eq := fn.1.2 x j l xj xl
      subst l
      obtain_dep ⟨n, s, t, nw, fs, ht, tag, qx, low⟩ := r
      have fs' : M.IsSetFunctionFromTo I s n B := ⟨fs.1, fs.2.1, fun u un => by
        obtain_dep ⟨y, yE, uy⟩ := fs.2.2 u un
        obtain_dep ⟨r, rj, yr⟩ := low u y uy
        exact ⟨y, ih j ji y yE r rj yr, uy⟩⟩
      exact closed x ⟨n, s, t, q, nw, fs', ht, tag, qx⟩
  intro x hx
  obtain_dep ⟨i, iw, xi⟩ := fn.2.2 x hx
  balance [all]

theorem ZF.fc_hull_proof_iff_l (Z : M.Models ZF) {ω X T K A H D x : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I K D X) (h : Fc_hull_d I ω X T K A H) :
    M.mem x H ↔ ∃ E f, Finite_d I ω E ∧ M.mem x E ∧ M.IsSetFunctionFromTo I f E ω ∧ Fc_rows_d I ω T K A E f := by
  constructor
  · intro hx
    have sub : M.MemberSubset A X := fun y hy => h.2.1 y (h.1 y hy)
    obtain_dep ⟨P, Q, H', _, fq, zero, step, union, h'⟩ := ZF.fc_hull_chain_l I Z hw fn sub
    have eq := fc_hull_unique_l I Z.1 h' h
    subst H'
    obtain_dep ⟨E, f, fe, _, xE, ff, rows⟩ := ZF.fc_chain_proof_l I Z hw fq zero step union x hx
    exact ⟨E, f, fe, xE, ff, rows⟩
  · rintro ⟨E, f, _, xE, ff, rows⟩
    exact ZF.fc_rows_sound_l I Z hw ff rows h.1 h.2.2.1 x xE

private set_predicate Fc_label_d / fc_label_m (ω T K A E f S e i q) in M using I :=
  ⟪∃ x, Formula.satisfies_orderedPairMem_iff(i, x, S) ∧
    ((x ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(q, e)) ∨
      (∃ j, Formula.satisfies_orderedPairMem_iff(x, j, f) ∧ Fc_local_d(ω, T, K, E, f, j, x, q)))⟫

/-- 枚举有限推导的各节点，并实际选定每个非种子节点的运算标签和实参。 -/
theorem ZF.fc_rows_label_l (Z : M.Models ZF) {ω T K A E f D X : M.Domain}
    (hw : M.IsOmega ω) (hf : Finite_d I ω E) (hK : M.IsSetFunctionFromTo I K D X)
    (rows : Fc_rows_d I ω T K A E f) :
    ∃ n S D' G, M.mem n ω ∧ M.IsSetBijectionFromTo I S n E ∧ M.IsSetFunctionFromTo I G n D' ∧
      ∀ i x q, M.PairMember I i x S → M.PairMember I i q G →
        M.mem x A ∨ ∃ j, M.PairMember I x j f ∧ Fc_local_d I ω T K E f j x q := by
  obtain_dep ⟨m, mw, le⟩ := hf
  obtain_dep ⟨n, S, nw, _, bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  obtain_dep ⟨e, _⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain_dep ⟨D', dd⟩ := KP.exists_insert (ZF.modelsKP Z) D e
  let ρ : Env M 8 := ⟨fun j => [e, S, f, E, A, K, T, ω].get j, fun _ => E⟩
  let φ : BinarySchema 8 := {code := closedₛ (fc_label_m (𝒞 := 𝒞) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i q : φ.denote ρ i q ↔ Fc_label_d I ω T K A E f S e i q := readₛ fc_label_sat_l I Z.1 ..
  obtain_dep ⟨G, fn, read⟩ := ZF.finite_uniformize_l I Z hw nw φ ρ (Y := D') (by
    intro i iw
    obtain_dep ⟨x, xE, ix⟩ := bij.1.1.2.2 i iw
    rcases rows x xE with xl | ⟨j, q, xj, h⟩
    · exact ⟨e, (dd e).mpr (.inr rfl), (sat i e).mpr ⟨x, ix, .inl ⟨xl, rfl⟩⟩⟩
    · have val := h
      obtain_dep ⟨_, _, _, _, _, _, _, qx, _⟩ := val
      exact ⟨q, (dd q).mpr (.inl (hK.input_mem_of_pairMember qx)), (sat i q).mpr ⟨x, ix, .inr ⟨j, xj, h⟩⟩⟩)
  refine ⟨n, S, D', G, nw, bij, fn, fun i x q ix iq => ?_⟩
  obtain_dep ⟨y, iy, row⟩ := (sat i q).mp (read i q iq)
  have he := bij.1.1.1.2 i y x iy ix
  exact he ▸ row.imp_left And.left

end YesMetaZFC.SetTheory
