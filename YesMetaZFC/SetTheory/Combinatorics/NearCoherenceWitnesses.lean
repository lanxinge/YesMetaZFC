import YesMetaZFC.SetTheory.Combinatorics.NearCoherence
import YesMetaZFC.SetTheory.Combinatorics.RoundedIntervals

/-! # Blass 的支配数规模近相干见证族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem ev_push_image_mem_l (h : M.Models ZF) {ω f U V A T} (ff : M.IsSetFunctionFromTo I f ω ω)
    (hu : IsFilter_d ω U) (push : Fi_push_d I ω f U V) (au : M.mem A U) (im : Ev_image_d I f A T) : M.mem T V := by
  obtain ⟨B, hb⟩ := fe_pull_exists_l I h ff T
  have ab i (hi : M.mem i A) : M.mem i B := by
    obtain ⟨j, _, ij⟩ := ff.2.2 i (hu.1 A au i hi)
    exact (hb i).mpr ⟨j, (im j).mpr ⟨i, hi, ij⟩, ij⟩
  exact (push T).mpr ⟨fun j hj => ((im j).mp hj).elim fun i ⟨_, ij⟩ => ff.output_mem_of_pairMember ij,
    B, hu.2.2.1 A B au ab (fun i hi => ((hb i).mp hi).elim fun j ⟨_, ij⟩ => ff.input_mem_of_pairMember ij), hb⟩

private theorem ev_round_witness_l (h : M.Models ZF) {ω P U V f Q h₀ p q n} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hu : Maximal_d ω U) (hv : Maximal_d ω V)
    (uf : Ev_free_d I ω U) (vf : Ev_free_d I ω V)
    (ff : M.IsSetFunctionFromTo I f ω ω) (fu : Fi_push_d I ω f U Q) (fv : Fi_push_d I ω f V Q)
    (rounds : Ev_adjacent_rounds_d I ω h₀ p q) (nw : M.mem n ω)
    (fiber : ∀ x y j b, M.mem x ω → ¬ M.mem x n → M.PairMember I x j f → M.PairMember I y j f →
      M.PairMember I x b h₀ → Ev_ord_le_d y b)
    (hfn : M.IsSetFunctionFromTo I h₀ ω ω) : Ev_common_push_d I ω U V p ∨ Ev_common_push_d I ω U V q := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨pf, fp, qf, fq, near⟩ := rounds
  obtain ⟨P₁, pp₁, pu⟩ := fi_push_ultra_l I h pf hu
  obtain ⟨P₂, pp₂, pv⟩ := fi_push_ultra_l I h pf hv
  obtain ⟨Q₁, qq₁, qu⟩ := fi_push_ultra_l I h qf hu
  obtain ⟨Q₂, qq₂, qv⟩ := fi_push_ultra_l I h qf hv
  classical
  by_cases ep : P₁ = P₂
  · exact Or.inl ⟨pf, fp, P₁, pp₁, ep.symm ▸ pp₂⟩
  by_cases eq : Q₁ = Q₂
  · exact Or.inr ⟨qf, fq, Q₁, qq₁, eq.symm ▸ qq₂⟩
  obtain ⟨A, B, au, bv, psep⟩ := ev_push_separate_l I h hP pp₁ pp₂ pu pv ep pf pf
  obtain ⟨A', B', au', bv', qsep⟩ := ev_push_separate_l I h hP qq₁ qq₂ qu qv eq qf qf
  obtain ⟨Tail, hTail⟩ := KP.difference_exists_d K n ω
  have nf : Finite_d I ω n := ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ h => h)⟩
  have twU := (maximal_decides_d K hP hu (hw.transitive K n nw) hTail).resolve_left (uf n nf)
  have twV := (maximal_decides_d K hP hv (hw.transitive K n nw) hTail).resolve_left (vf n nf)
  obtain ⟨C, cu, ca, ca'⟩ := hu.1.2.2.2 A A' au au'
  obtain ⟨D, dv, db, db'⟩ := hv.1.2.2.2 B B' bv bv'
  obtain ⟨X, xu, xc, xt⟩ := hu.1.2.2.2 C Tail cu twU
  obtain ⟨Y, yv, yd, yt⟩ := hv.1.2.2.2 D Tail dv twV
  obtain ⟨W, wX⟩ := ev_image_l I h ff (hu.1.1 X xu)
  obtain ⟨W', wY⟩ := ev_image_l I h ff (hv.1.1 Y yv)
  have filt : IsFilter_d ω Q := by
    obtain ⟨Q', push, hq, _⟩ := fi_push_l I h ff hu.1 hu.2.1
    have e := h.1.eq_of_same_members Q Q' (fun T => (fu T).trans (push T).symm)
    exact e.symm ▸ hq
  have proper : Proper_d Q := by
    intro T ht
    obtain ⟨_, B, bu, pre⟩ := (fu T).mp ht
    obtain ⟨x, hx⟩ := hu.2.1 B bu
    exact ((pre x).mp hx).imp fun y hy => hy.1
  have wq := ev_push_image_mem_l I h ff hu.1 fu xu wX
  have wq' := ev_push_image_mem_l I h ff hv.1 fv yv wY
  obtain ⟨T, tq, tw, tw'⟩ := filt.2.2.2 W W' wq wq'
  obtain ⟨j, hj⟩ := proper T tq
  obtain ⟨x, hx, xj⟩ := (wX j).mp (tw j hj)
  obtain ⟨y, hy, yj⟩ := (wY j).mp (tw' j hj)
  have xw := hu.1.1 X xu x hx
  have yw := hv.1.1 Y yv y hy
  have impossibleP k (xp : M.PairMember I x k p) (yp : M.PairMember I y k p) : False := psep x y k (ca x (xc x hx)) (db y (yd y hy)) xp yp
  have impossibleQ k (xq : M.PairMember I x k q) (yq : M.PairMember I y k q) : False := qsep x y k (ca' x (xc x hx)) (db' y (yd y hy)) xq yq
  exfalso
  rcases o.compare_eq_l h.1 xw yw with e | xy | yx
  · obtain ⟨k, _, xk⟩ := pf.2.2 x xw
    exact impossibleP k xk (e ▸ xk)
  · obtain ⟨b, _, xb⟩ := hfn.2.2 x xw
    rcases near x y b yw (Or.inl xy) xb (fiber x y j b xw ((hTail x).mp (xt x hx)).2 xj yj xb) with
      ⟨k, xk, yk⟩ | ⟨k, xk, yk⟩
    · exact impossibleP k xk yk
    · exact impossibleQ k xk yk
  · obtain ⟨b, _, yb⟩ := hfn.2.2 y yw
    rcases near y x b xw (Or.inl yx) yb (fiber y x j b yw ((hTail y).mp (yt y hy)).2 yj xj yb) with
      ⟨k, yk, xk⟩ | ⟨k, yk, xk⟩
    · exact impossibleP k xk yk
    · exact impossibleQ k xk yk

private set_predicate Ev_round_code_d / ev_round_code_m (ω h r) in M using I :=
  ⟪∃ p q, OrderedPairConvention.Interpretation.satisfies_code_iff(r, p, q) ∧ Ev_adjacent_rounds_d(ω, h, p, q)⟫

private set_predicate Ev_round_map_d / ev_round_map_m (R t) in M using I :=
  ⟪∃ h r p q, Formula.satisfies_orderedPairMem_iff(h, r, R) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r, p, q) ∧
    (Formula.satisfies_extensionalEq_iff_eq(t, p) ∨ Formula.satisfies_extensionalEq_iff_eq(t, q))⟫

private set_predicate Ev_round_pick_d / ev_round_pick_m (R z i t) in M using I :=
  ⟪∃ h b r p q, OrderedPairConvention.Interpretation.satisfies_code_iff(i, h, b) ∧ Formula.satisfies_orderedPairMem_iff(h, r, R) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r, p, q) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ Formula.satisfies_extensionalEq_iff_eq(t, p)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ Formula.satisfies_extensionalEq_iff_eq(t, q)))⟫

/-- 一个支配族的两种取整像足以见证所有近相干的超滤子对。 -/
theorem ev_near_witnesses_l (Z : M.Models ZFC) {ω P N d D} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (di : M.IsInfiniteCardinal I ω d) (dom : Ev_dom_d I ω N D) (ds : M.CardinalLessOrEqual I D d) :
    ∃ L, M.CardinalLessOrEqual I L d ∧ (∀ t, M.mem t L → M.IsSetFunctionFromTo I t ω ω ∧ Fi_finite_to_one_d I ω t) ∧
      ∀ U V f, Maximal_d ω U → Maximal_d ω V → Ev_free_d I ω U → Ev_free_d I ω V → Ev_common_push_d I ω U V f →
        ∃ t, M.mem t L ∧ Ev_common_push_d I ω U V t := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 1 := {code := closedₛ (ev_round_code_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat f r : φ.denote ρ f r ↔ Ev_round_code_d I ω f r := readₛ ev_round_code_sat_l I h.1 ..
  obtain ⟨_, R, rf, read⟩ := ZFC.collect_choice_l I Z φ ρ D (fun f hf => by
    obtain ⟨p, q, rounds⟩ := ev_adjacent_rounds_l I Z hw ((hN f).mp (dom.1 f hf))
    obtain ⟨r, hr⟩ := I.total p q
    exact ⟨r, (sat f r).mpr ⟨p, q, hr, rounds⟩⟩)
  let ψ : UnarySchema 1 := {code := closedₛ (ev_round_map_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  obtain ⟨L, hL⟩ := ZF.separation_exists_d h ψ η N
  have maps t : M.mem t L ↔ Ev_round_map_d I R t := by
    have decode : ψ.denote η t ↔ Ev_round_map_d I R t := readₛ ev_round_map_sat_l I h.1 ..
    refine (hL t).trans ((and_congr_right fun _ => decode).trans ⟨And.right, fun data => ⟨?_, data⟩⟩)
    obtain ⟨f, r, p, q, fr, code, eq⟩ := data
    obtain ⟨p', q', code', props⟩ := (sat f r).mp (read f r fr)
    obtain ⟨rfl, rfl⟩ := I.injective code code'
    exact eq.elim (fun e => e.symm ▸ (hN p).mpr props.1) (fun e => e.symm ▸ (hN q).mpr props.2.2.1)
  obtain ⟨z, hz, zw⟩ := hw.1.1
  obtain ⟨o, zo, ow⟩ := hw.1.2 z zw
  have zo' : z ≠ o := fun e => hz z (e.symm ▸ zo.predecessor_mem)
  obtain ⟨B, hB⟩ := KP.exists_pair K z o
  obtain ⟨E, hE⟩ := ZF.exists_cartesianProduct h I D B
  have eSize := ZF.infinite_product_l I h hw di ds (by
    obtain ⟨g, hg⟩ := di.2
    obtain ⟨u, hu⟩ := ZF.exists_inclusionInjection h I (source := B) (target := ω)
      (fun x hx => ((hB x).mp hx).elim (fun e => e.symm ▸ zw) (fun e => e.symm ▸ ow))
    exact ZF.exists_compositionInjection h I hu hg) hE
  let θ : BinarySchema 2 := {code := closedₛ (ev_round_pick_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let σ := η.push z
  have select i t : θ.denote σ i t ↔ Ev_round_pick_d I R z i t := readₛ ev_round_pick_sat_l I h.1 ..
  obtain ⟨_, v, vf, pick⟩ := ZFC.collect_choice_l I Z θ σ E (fun i ie => by
    obtain ⟨f, fd, b, bb, ib⟩ := (hE i).mp ie
    obtain ⟨r, _, fr⟩ := rf.2.2 f fd
    obtain ⟨p, q, code, _⟩ := (sat f r).mp (read f r fr)
    rcases (hB b).mp bb with eq | eq
    · exact ⟨p, (select i p).mpr ⟨f, b, r, p, q, ib, fr, code, Or.inl ⟨eq, rfl⟩⟩⟩
    · exact ⟨q, (select i q).mpr ⟨f, b, r, p, q, ib, fr, code, Or.inr ⟨fun h => zo' (h.symm.trans eq), rfl⟩⟩⟩)
  have vc : M.IsSetFunctionFromTo I v E L := ⟨vf.1, vf.2.1, fun i ie => (vf.2.2 i ie).imp fun t ht => by
    obtain ⟨f, _, r, p, q, _, fr, code, eq⟩ := (select i t).mp (pick i t ht.2)
    exact ⟨(maps t).mpr ⟨f, r, p, q, fr, code, eq.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩, ht.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I v E L := by
    intro t tl
    obtain ⟨f, r, p, q, fr, code, eq⟩ := (maps t).mp tl
    have fd := rf.input_mem_of_pairMember fr
    have choose b (bb : M.mem b B) : ∃ i u, M.mem i E ∧ M.PairMember I i u v ∧
        ((b = z ∧ u = p) ∨ (b ≠ z ∧ u = q)) := by
      obtain ⟨i, ib⟩ := I.total f b
      have ie := (hE i).mpr ⟨f, fd, b, bb, ib⟩
      obtain ⟨u, _, iu⟩ := vc.2.2 i ie
      obtain ⟨f', b', r', p', q', ib', fr', code', spec⟩ := (select i u).mp (pick i u iu)
      obtain ⟨rfl, rfl⟩ := I.injective ib ib'
      have er := rf.1.2 f r r' fr fr'
      subst r'
      obtain ⟨rfl, rfl⟩ := I.injective code code'
      exact ⟨i, u, ie, iu, spec⟩
    rcases eq with rfl | rfl
    · obtain ⟨i, u, ie, iu, spec⟩ := choose z ((hB z).mpr (Or.inl rfl))
      exact spec.elim (fun h => ⟨i, ie, h.2 ▸ iu⟩) (fun h => (h.1 rfl).elim)
    · obtain ⟨i, u, ie, iu, spec⟩ := choose o ((hB o).mpr (Or.inr rfl))
      exact spec.elim (fun h => (zo' h.1.symm).elim) (fun h => ⟨i, ie, h.2 ▸ iu⟩)
  refine ⟨L, ZF.ordinal_image_bound_l I h di.1.1 eSize vc onto, ?_, ?_⟩
  · intro t tl
    obtain ⟨f, r, p, q, fr, code, eq⟩ := (maps t).mp tl
    obtain ⟨p', q', code', props⟩ := (sat f r).mp (read f r fr)
    obtain ⟨rfl, rfl⟩ := I.injective code code'
    exact eq.elim (fun e => e.symm ▸ ⟨props.1, props.2.1⟩) (fun e => e.symm ▸ ⟨props.2.2.1, props.2.2.2.1⟩)
  · intro U V f hu hv uf vf ⟨ff, ft, Q, fu, fv⟩
    let ident := Definitional.Project.BinarySchema.identityValue
    let τ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
    have idspec x y : ident.denote τ x y ↔ x = y := Formula.denote_identityValue_iff h.1 τ x y
    obtain ⟨idω, idf, idread⟩ := ZF.exists_setFunctionFromTo_of_denote h I ident τ (source := ω) (target := ω)
      (fun x _ => ⟨x, (idspec x x).mpr rfl⟩)
      (fun x _ y z hy hz => ((idspec x y).mp hy).symm.trans ((idspec x z).mp hz))
      (fun x y hx hy => (idspec x y).mp hy ▸ hx)
    obtain ⟨m, mf, bounds⟩ := ev_fiber_upper_l I h hw ff idf ft
    obtain ⟨g, gf, comp⟩ := ZF.exists_compositionFunction h I ff mf
    obtain ⟨h₀, hd, n, nw, eventually⟩ := dom.2 g ((hN g).mpr gf)
    have hfn := (hN h₀).mp (dom.1 h₀ hd)
    obtain ⟨r, _, fr⟩ := rf.2.2 h₀ hd
    obtain ⟨p, q, code, props⟩ := (sat h₀ r).mp (read h₀ r fr)
    have cap x y j b (xw : M.mem x ω) (xn : ¬ M.mem x n) (xj : M.PairMember I x j f) (yj : M.PairMember I y j f)
        (xb : M.PairMember I x b h₀) : Ev_ord_le_d y b := by
      obtain ⟨a, _, ja⟩ := mf.2.2 j (ff.output_mem_of_pairMember xj)
      have yy := (idread y y).mpr ⟨ff.input_mem_of_pairMember yj, (idspec y y).mpr rfl⟩
      have ya := bounds y j y a yj yy ja
      have xa := (comp x a).mpr ⟨xw, j, xj, ja⟩
      have ab := eventually x xw xn a b xa xb
      rcases ya with ya | rfl <;> rcases ab with ab | rfl
      · exact Or.inl (((hw.isOrdinal K).mem (hfn.output_mem_of_pairMember xb)).transitive a ab y ya)
      · exact Or.inl ya
      · exact Or.inl ab
      · exact Or.inr rfl
    rcases ev_round_witness_l I h hw hP hu hv uf vf ff fu fv props nw cap hfn with common | common
    · exact ⟨p, (maps p).mpr ⟨h₀, r, p, q, fr, code, Or.inl rfl⟩, common⟩
    · exact ⟨q, (maps q).mpr ⟨h₀, r, p, q, fr, code, Or.inr rfl⟩, common⟩

end YesMetaZFC.SetTheory.Combinatorics
