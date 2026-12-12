import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Combinatorics.Eventual
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 有限正交的对角并

每个旧成员给出一条最小截断函数。公共最终上界在每一行只删除有限点，
同时保证每个旧成员只能从内部有限多行进入对角并。
-/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cut_hit_d / cut_hit_m (C e i k) in M using I :=
  ⟪∀ A, Formula.satisfies_orderedPairMem_iff(i, A, C) → ∀ x ∈ A, x ∈ e → x ∈ k⟫

private set_predicate Cut_d / cut_m (ω C e i k) in M using I :=
  ⟪(∃ l ∈ ω, Cut_hit_d(C, e, i, l)) → Cut_hit_d(C, e, i, k)⟫

private set_predicate Cut_min_d / cut_min_m (ω C e i k) in M using I :=
  ⟪Cut_d(ω, C, e, i, k) ∧ ∀ j ∈ k, ¬ Cut_d(ω, C, e, i, j)⟫

private set_predicate Cut_row_d / cut_row_m (ω C e f) in M using I :=
  ⟪∀ i ∈ ω, ∀ k, Formula.satisfies_orderedPairMem_iff(i, k, f) → Cut_min_d(ω, C, e, i, k)⟫

private set_predicate Cut_family_d / cut_family_m (ω C E f) in M using I :=
  ⟪∃ e ∈ E, Cut_row_d(ω, C, e, f)⟫

set_predicate Fe_trim_d / fe_trim_m (ω C g x) in M using I :=
  ⟪∃ i ∈ ω, ∃ A k, Formula.satisfies_orderedPairMem_iff(i, A, C) ∧
    Formula.satisfies_orderedPairMem_iff(i, k, g) ∧ x ∈ A ∧ ¬ x ∈ k⟫

private theorem fe_cut_unique_l (Z : M.Models ZF) {ω C e i k l} (hω : M.IsOmega ω)
    (hk : M.mem k ω) (hl : M.mem l ω) (h : Cut_min_d I ω C e i k) (g : Cut_min_d I ω C e i l) : k = l :=
  ((hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hk hl).elim id
    (fun h' => (h'.elim (fun hkl => g.2 k hkl h.1) (fun hlk => h.2 l hlk g.1)).elim)

/-- 最小截断在 ZF 内逐点定义，截断函数及其成族过程均由唯一性得到。 -/
private theorem fe_cut_row_l (Z : M.Models ZF) {ω C e} (hω : M.IsOmega ω) :
    ∃ f, M.IsSetFunctionFromTo I f ω ω ∧ Cut_row_d I ω C e f := by
  let ψ : BinarySchema 3 := {code := closedₛ (.conj (.mem .newest (.bound 4))
    (cut_min_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))}
  let η : Env M 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C).push e
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C |>.push e
  have read i k : ψ.denote ρ i k ↔ M.mem k ω ∧ Cut_min_d I ω C e i k := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, cut_min_sat_l I]
    rfl
  obtain ⟨f, hf, hread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := ω) (target := ω) (by
    intro i _
    let ζ := η.push i
    let θ : UnarySchema 4 := {code := closedₛ (cut_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have sat k : θ.denote ζ k ↔ Cut_d I ω C e i k := readₛ cut_sat_l I _ _ _ _ _ _
    obtain ⟨D, hD⟩ := ZF.separation_exists_d Z θ ζ ω
    have hd k : M.mem k D ↔ M.mem k ω ∧ Cut_d I ω C e i k := (hD k).trans (and_congr_right fun _ => sat k)
    have ne : ∃ k, M.mem k D := by
      classical
      by_cases h : ∃ k, M.mem k ω ∧ Cut_hit_d I C e i k
      · obtain ⟨k, hk, hc⟩ := h
        exact ⟨k, (hd k).mpr ⟨hk, fun _ => hc⟩⟩
      · obtain ⟨k, _, hk⟩ := hω.1.1
        exact ⟨k, (hd k).mpr ⟨hk, fun h' => (h h').elim⟩⟩
    obtain ⟨k, hkD, hk⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
    obtain ⟨hkω, hcut⟩ := (hd k).mp hkD
    exact ⟨k, (read i k).mpr ⟨hkω, hcut, fun j hj hcut =>
      hk j ((hd j).mpr ⟨hω.transitive (ZF.modelsKP Z) k hkω j hj, hcut⟩) hj⟩⟩) (by
    intro i _ k l hk hl
    obtain ⟨hkω, hk⟩ := (read i k).mp hk
    obtain ⟨hlω, hl⟩ := (read i l).mp hl
    exact fe_cut_unique_l I Z hω hkω hlω hk hl) (fun i k _ h => ((read i k).mp h).1)
  exact ⟨f, hf, fun i _ k hik => ((read i k).mp ((hread i k).mp hik).2).2⟩

/-- 内部自然数值列的任一内部有限前缀具有统一上界。 -/
theorem fe_prefix_bound_l (Z : M.Models ZF) {ω n f} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hf : M.IsSetFunctionFromTo I f ω ω) :
    ∃ k, M.mem k ω ∧ ∀ i j, M.mem i n → M.PairMember I i j f → M.mem j k := by
  let θ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 2)
    (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2)))}
  let ρ := (⟨fun _ => n, fun _ => n⟩ : Env M 1).push f
  obtain ⟨D, hD⟩ := ZF.separation_exists_d Z θ ρ ω
  have hd j : M.mem j D ↔ ∃ i, M.mem i n ∧ M.PairMember I i j f := by
    have r : θ.denote ρ j ↔ ∃ i, M.mem i n ∧ M.PairMember I i j f := by
      simp only [θ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_orderedPairMem_iff I]
      rfl
    exact (hD j).trans ⟨fun h => r.mp h.2, fun ⟨i, hi, h⟩ => ⟨hf.output_mem_of_pairMember h, r.mpr ⟨i, hi, h⟩⟩⟩
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have sat i j : (RelationSchema.setCoded 𝒞).denote η i j ↔ M.PairMember I i j f :=
    BinarySchema.denote_setCoded_iff I η i j
  have hfin := ZF.finite_defined_image_l I Z hω
    (⟨n, hn, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ : Finite_d I ω n)
    (RelationSchema.setCoded 𝒞) η (fun i hi => by
      obtain ⟨j, _, hij⟩ := hf.2.2 i (hω.transitive (ZF.modelsKP Z) n hn i hi)
      exact ⟨j, (sat i j).mpr hij⟩) (fun i _ j k hj hk => hf.1.2 i j k ((sat i j).mp hj) ((sat i k).mp hk))
    (fun j => (hd j).trans (exists_congr fun i => and_congr_right fun _ => (sat i j).symm))
  obtain ⟨k, hk, h⟩ := (fe_fin_iff_bound_l I Z hω (fun x hx => ((hD x).mp hx).1)).mp hfin
  exact ⟨k, hk, fun i j hi hj => h j ((hd j).mpr ⟨i, hi, hj⟩)⟩

/-- 截断函数只约束有限交的行，其余坐标取空截断。 -/
private theorem fe_diag_cut_l (Z : M.Models ZF) {ω N C E κ a} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hb : Ev_b_d I ω N κ)
    (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a) :
    ∃ g, M.mem g N ∧ ∀ e, M.mem e E →
      ∃ f, M.mem f N ∧ Cut_row_d I ω C e f ∧ Ev_le_d I ω f g := by
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  let θ : UnarySchema 3 := {code := closedₛ (cut_family_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain ⟨F, hF⟩ := ZF.separation_exists_d Z θ (η.push E) N
  have hf f : M.mem f F ↔ M.mem f N ∧ Cut_family_d I ω C E f :=
    (hF f).trans (and_congr_right fun _ => by exact readₛ cut_family_sat_l I _ _ _ _ _)
  let ψ : BinarySchema 2 := {code := closedₛ (.conj (Formula.isFunctionFromTo 𝒞 .newest (.bound 3) (.bound 3))
    (cut_row_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest))}
  have read e f : ψ.denote η e f ↔ M.IsSetFunctionFromTo I f ω ω ∧ Cut_row_d I ω C e f := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_isFunctionFromTo_iff I Z.1,
      cut_row_sat_l I]
    rfl
  obtain ⟨G, hG, hGspec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := E) (target := F) (by
    intro e _
    obtain ⟨f, ff, h⟩ := fe_cut_row_l I Z (C := C) (e := e) hω
    exact ⟨f, (read e f).mpr ⟨ff, h⟩⟩) (by
    intro e _ f g hfg hgg
    have unique {f g} (hf : M.IsSetFunctionFromTo I f ω ω) (hg : M.IsSetFunctionFromTo I g ω ω)
        (hf' : Cut_row_d I ω C e f) (hg' : Cut_row_d I ω C e g) {i k} (hik : M.PairMember I i k f) :
        M.PairMember I i k g := by
      have hi := hf.input_mem_of_pairMember hik
      obtain ⟨l, hl, hil⟩ := hg.2.2 i hi
      have eq := fe_cut_unique_l I Z hω (hf.output_mem_of_pairMember hik) hl (hf' i hi k hik) (hg' i hi l hil)
      exact eq.symm ▸ hil
    obtain ⟨ff, frow⟩ := (read e f).mp hfg
    obtain ⟨gf, grow⟩ := (read e g).mp hgg
    exact ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1 (fun _ _ =>
      ⟨unique ff gf frow grow, unique gf ff grow frow⟩)) (by
    intro e f he h
    obtain ⟨ff, fr⟩ := (read e f).mp h
    exact (hf f).mpr ⟨(hN f).mpr ff, e, he, fr⟩)
  have onto f (hm : M.mem f F) : ∃ e, M.mem e E ∧ M.PairMember I e f G := by
    obtain ⟨hn, e, he, hr⟩ := (hf f).mp hm
    exact ⟨e, he, (hGspec e f).mpr ⟨he, (read e f).mpr ⟨(hN f).mp hn, hr⟩⟩⟩
  obtain ⟨g, hg, hb⟩ := ev_small_bound_l I hb ha (fun f hm => ((hf f).mp hm).1)
    (ZF.ordinal_image_bound_l I Z (hκ.mem ha) hE hG onto)
  refine ⟨g, hg, fun e he => ?_⟩
  obtain ⟨f, hfF, hef⟩ := hG.2.2 e he
  exact ⟨f, ((hf f).mp hfF).1, ((read e f).mp ((hGspec e f).mp hef).2).2, hb f hfF⟩

private theorem fe_cut_trace_l (Z : M.Models ZF) {ω P C e i A} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hiA : M.PairMember I i A C) (h : Fe_orth_d I ω A e) :
    ∃ k, M.mem k ω ∧ Cut_hit_d I C e i k := by
  obtain ⟨T, hT⟩ := KP.intersection_exists_d (ZF.modelsKP Z) A e
  have ht : M.MemberSubset T ω := fun x hx => (hP A).mp (hC.output_mem_of_pairMember hiA) x ((hT x).mp hx).1
  obtain ⟨k, hk, hTk⟩ := (fe_fin_iff_bound_l I Z hω ht).mp ((fe_orth_iff_inter_l I Z hT).mp h)
  exact ⟨k, hk, fun B hiB x hx he => hTk x ((hT x).mpr ⟨hC.1.2 i B A hiB hiA ▸ hx, he⟩)⟩

/-- 每个旧成员最终可用同一个函数截断与它有限相交的所有行。 -/
theorem fe_diag_bound_l (Z : M.Models ZF) {ω P N C E κ a} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a) :
    ∃ g, M.mem g N ∧ ∀ e, M.mem e E → ∃ n, M.mem n ω ∧ ∀ i A k,
      ¬ M.mem i n → M.PairMember I i A C → M.PairMember I i k g →
      Fe_orth_d I ω A e → ∀ x, M.mem x A → M.mem x e → M.mem x k := by
  obtain ⟨g, hg, cut⟩ := fe_diag_cut_l I Z (C := C) hω hN hb hκ ha hE
  refine ⟨g, hg, fun e he => ?_⟩
  obtain ⟨f, hf, row, n, hn, dom⟩ := cut e he
  refine ⟨n, hn, fun i A k hi hiA hik h x hx he => ?_⟩
  have hiω := hC.input_mem_of_pairMember hiA
  obtain ⟨j, _, hij⟩ := ((hN f).mp hf).2.2 i hiω
  have hxj := (row i hiω j hij).1 (fe_cut_trace_l I Z hω hP hC hiA h) A hiA x hx he
  exact (dom i hiω hi j k hij hik).elim
    (fun hjk => ((hω.members_areOrdinals (ZF.modelsKP Z) k ((hN g).mp hg |>.output_mem_of_pairMember hik)).transitive j hjk x hxj))
    (fun h => h ▸ hxj)

/-- 少于无界数个正交要求可由同一个对角并满足，且保留每一行的余有限尾部。 -/
theorem fe_diag_union_l (Z : M.Models ZF) {ω P N C E κ a} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a)
    (h : ∀ e, M.mem e E → ∀ i A, M.PairMember I i A C → Fe_orth_d I ω A e) :
    ∃ g R, M.mem g N ∧ (∀ x, M.mem x R ↔ M.mem x ω ∧ Fe_trim_d I ω C g x) ∧
      (∀ i A, M.PairMember I i A C → Fe_subset_d I ω A R) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω R e := by
  obtain ⟨g, hg, cut⟩ := fe_diag_cut_l I Z (C := C) hω hN hb hκ ha hE
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have gf := (hN g).mp hg
  let τ : UnarySchema 3 := {code := closedₛ (fe_trim_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain ⟨R, hR⟩ := ZF.separation_exists_d Z τ (η.push g) ω
  have hr x : M.mem x R ↔ M.mem x ω ∧ Fe_trim_d I ω C g x :=
    (hR x).trans (and_congr_right fun _ => by exact readₛ fe_trim_sat_l I _ _ _ _ _)
  refine ⟨g, R, hg, hr, ?_, ?_⟩
  · intro i A hiA
    have hi := hC.input_mem_of_pairMember hiA
    have hA := (hP A).mp (hC.output_mem_of_pairMember hiA)
    obtain ⟨k, hk, hik⟩ := gf.2.2 i hi
    exact (fe_subset_tail_l I Z hω hA).mpr ⟨k, hk, fun x hx hk => (hr x).mpr
      ⟨hA x hx, i, hi, A, k, hiA, hik, hx, hk⟩⟩
  · intro e he
    obtain ⟨f, hf, row, n, hn, hd⟩ := cut e he
    have ff := (hN f).mp hf
    obtain ⟨k, hk, hprefix⟩ := fe_prefix_bound_l I Z hω hn ff
    refine ⟨k, ⟨k, hk, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩, fun x hx hxe => ?_⟩
    obtain ⟨_, i, hi, A, b, hiA, hib, hxA, hxb⟩ := (hr x).mp hx
    obtain ⟨j, _, hij⟩ := ff.2.2 i hi
    have hxj := (row i hi j hij).1 (fe_cut_trace_l I Z hω hP hC hiA (h e he i A hiA)) A hiA x hxA hxe
    classical
    by_cases hin : M.mem i n
    · exact (hω.members_areOrdinals (ZF.modelsKP Z) k hk).transitive j (hprefix i j hin hij) x hxj
    · exact (hxb ((hd i hi hin j b hij hib).elim
        (fun hjb => (hω.members_areOrdinals (ZF.modelsKP Z) b (gf.output_mem_of_pairMember hib)).transitive j hjb x hxj)
        (fun h => h ▸ hxj))).elim

end YesMetaZFC.SetTheory.Combinatorics
