import YesMetaZFC.SetTheory.Combinatorics.NearCoherenceWitnesses
import YesMetaZFC.SetTheory.Combinatorics.SplittingDomination

/-! # Blass–Mildenberger：低于分裂数的商序支配族迫使近相干 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem ev_shift_index_l (h : M.Models ZF) {ω p} (hw : M.IsOmega ω)
    (pf : M.IsSetFunctionFromTo I p ω ω) (finite : Fi_finite_to_one_d I ω p) :
    ∃ q, M.IsSetFunctionFromTo I q ω ω ∧ Fi_finite_to_one_d I ω q ∧
      ∀ x m, M.PairMember I x m q ↔ ∃ n, M.PairMember I x n p ∧ M.SuccessorOf m n := by
  let φ : BinarySchema 0 := {code := closedₛ (Formula.isSuccessor .newest (.bound 1))}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have sat n m : φ.denote ρ n m ↔ M.SuccessorOf m n := by
    simp only [schema_eval, φ, Formula.satisfies_isSuccessor_iff]; rfl
  obtain ⟨s, sf, sr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω)
    (fun n nw => (hw.1.2 n nw).imp fun m hm => (sat n m).mpr hm.1)
    (fun n _ a b ha hb => Structure.SuccessorOf.eq h.1 ((sat n a).mp ha) ((sat n b).mp hb))
    (fun n m nw hm => (hw.1.2 n nw).elim fun b ⟨hb, bw⟩ => (hb.eq h.1 ((sat n m).mp hm)) ▸ bw)
  have st : Fi_finite_to_one_d I ω s := by
    intro y A ha
    classical
    by_cases ne : ∃ x, M.mem x A
    · obtain ⟨x, hx⟩ := ne
      obtain ⟨O, hO⟩ := KP.exists_empty (ZF.modelsKP h)
      refine ZF.finite_insert_l I h hw (a := x) (ZF.finite_empty_l I h hw hO) (fun k => ⟨fun hk => Or.inr ?_, ?_⟩)
      · have a := (sat k y).mp ((sr k y).mp ((ha k).mp hk)).2
        have b := (sat x y).mp ((sr x y).mp ((ha x).mp hx)).2
        exact Structure.SuccessorOf.predecessor_eq h.1 ((hw.isOrdinal (ZF.modelsKP h)).mem
          (sf.input_mem_of_pairMember ((ha k).mp hk))) a b
      · intro h
        exact h.elim (fun hk => (hO k hk).elim) (fun e => e.symm ▸ hx)
    · exact ZF.finite_empty_l I h hw (fun x hx => ne ⟨x, hx⟩)
  obtain ⟨q, qf, read⟩ := ZF.exists_compositionFunction h I pf sf
  exact ⟨q, qf, ev_finite_to_one_comp_l I h hw pf sf finite st read, fun x m => (read x m).trans ⟨
    fun ⟨_, n, xn, nm⟩ => ⟨n, xn, (sat n m).mp ((sr n m).mp nm).2⟩,
    fun ⟨n, xn, nm⟩ => ⟨pf.input_mem_of_pairMember xn, n, xn, (sr n m).mpr ⟨pf.output_mem_of_pairMember xn, (sat n m).mpr nm⟩⟩⟩⟩

private theorem ev_noncoherent_separate_l (h : M.Models ZF) {ω P U V f g} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hu : Maximal_d ω U) (hv : Maximal_d ω V)
    (no : ∀ t, ¬ Ev_common_push_d I ω U V t)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (ft : Fi_finite_to_one_d I ω f) (gt : Fi_finite_to_one_d I ω g) :
    ∃ A B, M.mem A U ∧ M.mem B V ∧ ∀ x y j, M.mem x A → M.mem y B →
      M.PairMember I x j f → M.PairMember I y j g → False := by
  obtain ⟨Q, fq, hu'⟩ := fi_push_ultra_l I h ff hu
  obtain ⟨R, gr, hv'⟩ := fi_push_ultra_l I h gf hv
  have ne : Q ≠ R := by
    intro eq
    obtain ⟨t, common⟩ := ev_common_of_two_l I h hw hP hu hv ff gf ft gt fq (eq.symm ▸ gr)
    exact no t common
  balance [ev_push_separate_l]

private set_predicate Ev_window_part_d / ev_window_part_m (p D x) in M using I :=
  ⟪∃ k ∈ D, ∃ n j, Formula.satisfies_orderedPairMem_iff(k, n, p) ∧ Formula.satisfies_orderedPairMem_iff(x, j, p) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n, j) ∨ Formula.satisfies_isSuccessor_iff(j, n))⟫

private set_predicate Ev_window_split_d / ev_window_split_m (ω U V h E) in M using I :=
  ⟪E ⊆ ω ∧ ∀ X t, X ⊆ ω → ¬ finite_sat_l(ω, X) →
    (∀ i j, Formula.satisfies_orderedPairMem_iff(i, j, t) ↔ Bg_next_d(X, i, j)) →
    Ev_mod_le_d(ω, U, t, h) → Ev_mod_le_d(ω, V, t, h) → Sp_split_d(ω, X, E)⟫

private theorem ev_window_set_l (h : M.Models ZF) (ω p D : M.Domain) :
    ∃ E, ∀ x, M.mem x E ↔ M.mem x ω ∧ Ev_window_part_d I p D x := by
  let φ : UnarySchema 2 := {code := closedₛ (ev_window_part_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => p, fun _ => p⟩ : Env M 1).push D
  obtain ⟨E, hE⟩ := ZF.separation_exists_d h φ ρ ω
  exact ⟨E, fun x => (hE x).trans (and_congr_right fun _ => by exact readₛ ev_window_part_sat_l I h.1 ..)⟩

private theorem ev_window_split_l (Z : M.Models ZFC) {ω P U V h₀} (hw : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (hu : Maximal_d ω U) (hv : Maximal_d ω V) (uf : Ev_free_d I ω U) (vf : Ev_free_d I ω V)
    (no : ∀ t, ¬ Ev_common_push_d I ω U V t) (hf : M.IsSetFunctionFromTo I h₀ ω ω) :
    ∃ E, Ev_window_split_d I ω U V h₀ E := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨a, ha⟩ := ev_boundaries_l I Z hw hf
  obtain ⟨p, pf, ft, block⟩ := ev_block_index_l I h hw ha
  obtain ⟨q, qf, qt, shift⟩ := ev_shift_index_l I h hw pf ft
  obtain ⟨A, B, au, bv, same⟩ := ev_noncoherent_separate_l I h hw hP hu hv no pf pf ft ft
  obtain ⟨A₁, B₁, au₁, bv₁, right⟩ := ev_noncoherent_separate_l I h hw hP hu hv no qf pf qt ft
  obtain ⟨A₂, B₂, au₂, bv₂, left⟩ := ev_noncoherent_separate_l I h hw hP hu hv no pf qf ft qt
  obtain ⟨S, su, sa, sa₁⟩ := hu.1.2.2.2 A A₁ au au₁
  obtain ⟨D, du, ds, da₂⟩ := hu.1.2.2.2 S A₂ su au₂
  obtain ⟨T, tv, tb, tb₁⟩ := hv.1.2.2.2 B B₁ bv bv₁
  obtain ⟨D', dv, dt, db₂⟩ := hv.1.2.2.2 T B₂ tv bv₂
  obtain ⟨E, hE⟩ := ev_window_set_l I h ω p D
  obtain ⟨E', hE'⟩ := ev_window_set_l I h ω p D'
  have dis : M.IsDisjoint E E' := by
    rintro x ⟨xe, xe'⟩
    obtain ⟨_, k, kd, n, j, kn, xj, rel⟩ := (hE x).mp xe
    obtain ⟨_, l, ld, m, i, lm, xi, rel'⟩ := (hE' x).mp xe'
    have eq := pf.1.2 x j i xj xi
    subst i
    have forbidden : n = m → False := fun e => same k l m (sa k (ds k kd)) (tb l (dt l ld)) (e ▸ kn) lm
    rcases rel with eq | eq <;> rcases rel' with e | e
    · exact forbidden (eq.trans e.symm)
    · exact left k l n (da₂ k kd) (db₂ l ld) kn ((shift l n).mpr ⟨m, lm, eq.symm ▸ e⟩)
    · exact right k l m (sa₁ k (ds k kd)) (tb₁ l (dt l ld)) ((shift k m).mpr ⟨n, kn, e.symm ▸ eq⟩) lm
    · exact forbidden (Structure.SuccessorOf.predecessor_eq h.1 (o.mem (pf.output_mem_of_pairMember kn)) eq e)
  refine ⟨E, fun x hx => ((hE x).mp hx).1, fun X t xw xi nex le le' => ?_⟩
  have hit {D E p'} (hp : Maximal_d ω p') (free : Ev_free_d I ω p')
      (dp : M.mem D p') (le : Ev_mod_le_d I ω p' t h₀)
      (es : ∀ x, M.mem x E ↔ M.mem x ω ∧ Ev_window_part_d I p D x) :
      ∀ F, Finite_d I ω F → ∃ x, M.mem x X ∧ M.mem x E ∧ ¬ M.mem x F := by
    intro F ff
    obtain ⟨O, hO⟩ := KP.intersection_exists_d K F ω
    obtain ⟨n, nw, bound⟩ := (fe_fin_iff_bound_l I h hw (fun x hx => ((hO x).mp hx).2)).mp
      (ZF.finite_subset_l I h ff (fun x hx => ((hO x).mp hx).1))
    obtain ⟨Tail, hTail⟩ := KP.difference_exists_d K n ω
    have tp := (maximal_decides_d K hP hp (hw.transitive K n nw) hTail).resolve_left
      (free n ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ h => h)⟩)
    obtain ⟨W, wp, cmp⟩ := le
    obtain ⟨R, rp, rd, rw⟩ := hp.1.2.2.2 D W dp wp
    obtain ⟨J, jp, jr, jt⟩ := hp.1.2.2.2 R Tail rp tp
    obtain ⟨k, hk⟩ := hp.2.1 J jp
    obtain ⟨kw, x, b, kx, kb, xb⟩ := (cmp k).mp (rw k (jr k hk))
    obtain ⟨xx, kx', _⟩ := (nex k x).mp kx
    obtain ⟨m, _, km⟩ := pf.2.2 k kw
    obtain ⟨l, _, xl⟩ := pf.2.2 x (xw x xx)
    have adjacent := ev_block_window_l I h hw ha (Or.inl kx') kb xb ((block k m).mp km).2 ((block x l).mp xl).2
    exact ⟨x, xx, (es x).mpr ⟨xw x xx, k, rd k (jr k hk), m, l, km, xl, adjacent⟩, fun xf =>
      ((hTail k).mp (jt k hk)).2 ((o.mem nw).transitive x (bound x ((hO x).mpr ⟨xf, xw x xx⟩)) k kx')⟩
  exact ⟨fun ⟨F, hf, orth⟩ => (hit hu uf du le hE F hf).elim fun x ⟨xx, xe, nf⟩ => nf (orth x xx xe),
    fun ⟨F, hf, cover⟩ => (hit hv vf dv le' hE' F hf).elim fun x ⟨xx, xe, nf⟩ =>
      (cover x xx).elim (fun xe' => dis x ⟨xe', xe⟩) nf⟩

/-- 若两个超滤子都有规模小于 s 的商序支配族，则存在共同有限对一推前。 -/
theorem ev_small_cof_near_l (Z : M.Models ZFC) {ω P N s μ U V A B} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (split : Sp_s_d I ω P s)
    (μs : M.mem μ s) (μi : M.IsInfiniteCardinal I ω μ) (hu : Maximal_d ω U) (hv : Maximal_d ω V)
    (uf : Ev_free_d I ω U) (vf : Ev_free_d I ω V) (da : Ev_mod_dom_d I ω N U A) (db : Ev_mod_dom_d I ω N V B)
    (as : M.CardinalLessOrEqual I A μ) (bs : M.CardinalLessOrEqual I B μ) : ∃ t, Ev_common_push_d I ω U V t := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  apply Classical.byContradiction
  intro no
  obtain ⟨H, hH⟩ := KP.exists_unionOfTwo K A B
  obtain ⟨D, dn, ds, max⟩ := ev_fin_sup_family_l I Z hw hN
    (fun f hf => ((hH f).mp hf).elim (da.1 f) (db.1 f)) μi (ZF.infinite_union_two_l I h hw μi as bs hH)
  let φ : BinarySchema 3 := {code := closedₛ (ev_window_split_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push U |>.push V
  have sat f E : φ.denote ρ f E ↔ Ev_window_split_d I ω U V f E := readₛ ev_window_split_sat_l I h.1 ..
  obtain ⟨_, a, af, read⟩ := ZFC.collect_choice_l I Z φ ρ D (fun f hf =>
    (ev_window_split_l I Z hw hP hu hv uf vf (fun t ht => no ⟨t, ht⟩) ((hN f).mp (dn f hf))).imp
      fun E he => (sat f E).mpr he)
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction h I af.1 af.2.1
  have fn : M.IsSetFunctionFromTo I a D S := ⟨af.1, af.2.1, fun f hf =>
    (af.2.2 f hf).imp fun E he => ⟨(hS E).mpr ⟨f, he.2⟩, he.2⟩⟩
  have ss := ZF.ordinal_image_bound_l I h μi.1.1 ds fn (fun E he => ((hS E).mp he).imp fun f fe =>
    ⟨fn.input_mem_of_pairMember fe, fe⟩)
  refine split.2 μ μs ⟨S, fun E he => (hP E).mpr (by
    obtain ⟨f, fe⟩ := (hS E).mp he
    exact ((sat f E).mp (read f E fe)).1), ?_, ss⟩
  intro X xw xi
  obtain ⟨t, tf, next⟩ := bg_next_function_l I h hw xw xi
  obtain ⟨f, fa, le⟩ := da.2 t ((hN t).mpr tf)
  obtain ⟨g, gb, le'⟩ := db.2 t ((hN t).mpr tf)
  obtain ⟨J, hj⟩ := KP.exists_pair K f g
  obtain ⟨O, hO⟩ := KP.exists_empty K
  obtain ⟨F, hF⟩ := KP.exists_singleton K f
  have ff := ZF.finite_insert_l I h hw (ZF.finite_empty_l I h hw hO)
    (fun x => (hF x).trans ⟨Or.inr, fun h => h.elim (fun h => (hO x h).elim) id⟩)
  have jf := ZF.finite_insert_l I h hw ff (fun x => (hj x).trans (or_congr (hF x).symm Iff.rfl))
  obtain ⟨u, ud, sup⟩ := max J (fun x hx => ((hj x).mp hx).elim
    (fun e => e.symm ▸ (hH f).mpr (Or.inl fa)) (fun e => e.symm ▸ (hH g).mpr (Or.inr gb))) jf
  obtain ⟨z, _, zw⟩ := hw.1.1
  have major v (vj : M.mem v J) : Ev_le_d I ω v u :=
    ⟨z, zw, fun i _ _ a b ia ib => (sup.2 i b ib).2 v vj a ia⟩
  have fv := (hN f).mp (da.1 f fa)
  have gv := (hN g).mp (db.1 g gb)
  have tu := ev_mod_le_trans_l I h hw hu.1 sup.1 le
    (ev_mod_le_of_eventual_l I h hw hP hu uf fv sup.1 (major f ((hj f).mpr (Or.inl rfl)))) fv.1
  have tv := ev_mod_le_trans_l I h hw hv.1 sup.1 le'
    (ev_mod_le_of_eventual_l I h hw hP hv vf gv sup.1 (major g ((hj g).mpr (Or.inr rfl)))) gv.1
  obtain ⟨E, es, ue⟩ := fn.2.2 u ud
  exact ⟨E, es, ((sat u E).mp (read u E ue)).2 X t xw xi next tu tv⟩

end YesMetaZFC.SetTheory.Combinatorics
