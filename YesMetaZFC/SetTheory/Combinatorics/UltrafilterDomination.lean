import YesMetaZFC.SetTheory.Combinatorics.CanjarStep
import YesMetaZFC.SetTheory.Filter.Extension

/-! # 模滤子的支配与小 π 基的限制 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_compare_d / ev_compare_m (f g i) in M using I :=
  ⟪∃ a b, Formula.satisfies_orderedPairMem_iff(i, a, f) ∧ Formula.satisfies_orderedPairMem_iff(i, b, g) ∧ Ev_ord_le_d(a, b)⟫

set_predicate Ev_compare_set_d / ev_compare_set_m (ω f g T) in M using I :=
  ⟪∀ i, i ∈ T ↔ i ∈ ω ∧ Ev_compare_d(f, g, i)⟫

set_predicate Ev_mod_le_d / ev_mod_le_m (ω p f g) in M using I :=
  ⟪∃ T ∈ p, Ev_compare_set_d(ω, f, g, T)⟫

set_predicate Ev_mod_dom_d / ev_mod_dom_m (ω N p H) in M using I :=
  ⟪H ⊆ N ∧ ∀ f ∈ N, ∃ g ∈ H, Ev_mod_le_d(ω, p, f, g)⟫

set_predicate Ev_pi_base_d / ev_pi_base_m (ω p B) in M using I :=
  ⟪(∀ A ∈ B, A ⊆ ω ∧ ¬ finite_sat_l(ω, A)) ∧ ∀ T ∈ p, ∃ A ∈ B, Fe_subset_d(ω, A, T)⟫

theorem ev_compare_set_l (h : M.Models ZF) (ω f g : M.Domain) : ∃ T, Ev_compare_set_d I ω f g T := by
  let φ : UnarySchema 2 := {code := closedₛ (ev_compare_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push g
  obtain ⟨T, hT⟩ := ZF.separation_exists_d h φ ρ ω
  exact ⟨T, fun i => (hT i).trans (and_congr_right fun _ => by exact readₛ ev_compare_sat_l I h.1 ..)⟩

theorem ev_mod_le_trans_l (h : M.Models ZF) {ω p f g u} (hw : M.IsOmega ω) (hp : IsFilter_d ω p)
    (gu : M.IsSetFunctionFromTo I u ω ω) (fg : Ev_mod_le_d I ω p f g) (gh : Ev_mod_le_d I ω p g u)
    (gf : M.IsSetFunction I g) : Ev_mod_le_d I ω p f u := by
  let o := hw.isOrdinal (ZF.modelsKP h)
  obtain ⟨X, xp, xx⟩ := fg
  obtain ⟨Y, yp, yy⟩ := gh
  obtain ⟨T, tt⟩ := ev_compare_set_l I h ω f u
  obtain ⟨D, dp, dx, dy⟩ := hp.2.2.2 X Y xp yp
  refine ⟨T, hp.2.2.1 D T dp (fun i hi => ?_) (fun i hi => ((tt i).mp hi).1), tt⟩
  obtain ⟨iw, a, b, ia, ib, ab⟩ := (xx i).mp (dx i hi)
  obtain ⟨_, b', c, ib', ic, bc⟩ := (yy i).mp (dy i hi)
  have e := gf.2 i b b' ib ib'
  subst b'
  refine (tt i).mpr ⟨iw, a, c, ia, ic, ?_⟩
  rcases ab with ab | rfl <;> rcases bc with bc | rfl
  · exact Or.inl ((o.mem (gu.output_mem_of_pairMember ic)).transitive b bc a ab)
  · exact Or.inl ab
  · exact Or.inl bc
  · exact Or.inr rfl

/-- 自由超滤子上的支配延续最终支配。 -/
theorem ev_mod_le_of_eventual_l (h : M.Models ZF) {ω P p f g} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hp : Maximal_d ω p) (free : ∀ T, Finite_d I ω T → ¬ M.mem T p)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (le : Ev_le_d I ω f g) : Ev_mod_le_d I ω p f g := by
  let K := ZF.modelsKP h
  obtain ⟨n, nw, le⟩ := le
  obtain ⟨D, hD⟩ := KP.difference_exists_d K n ω
  have nw' := hw.transitive K n nw
  have dp := (maximal_decides_d K hP hp nw' hD).resolve_left
    (free n ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ h => h)⟩)
  obtain ⟨T, hT⟩ := ev_compare_set_l I h ω f g
  refine ⟨T, hp.1.2.2.1 D T dp (fun i hi => ?_) (fun i hi => ((hT i).mp hi).1), hT⟩
  obtain ⟨iw, hin⟩ := (hD i).mp hi
  obtain ⟨a, _, ia⟩ := ff.2.2 i iw
  obtain ⟨b, _, ib⟩ := gf.2.2 i iw
  exact (hT i).mpr ⟨iw, a, b, ia, ib, le i iw hin a b ia ib⟩

/-- 若 π 基和模滤子共尾族同被 μ < d 控制，则两个小族不能同时存在。 -/
theorem ev_small_pi_obstruction_l (Z : M.Models ZFC) {ω N d μ p Bases H} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hd : Ev_d_d I ω N d)
    (μd : M.mem μ d) (μi : M.IsInfiniteCardinal I ω μ)
    (base : Ev_pi_base_d I ω p Bases) (bs : M.CardinalLessOrEqual I Bases μ)
    (dom : Ev_mod_dom_d I ω N p H) (hs : M.CardinalLessOrEqual I H μ) : False := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨g, gn, _, large⟩ := ev_canjar_step_l I Z hw hN hd μd μi bs hs base.1 dom.1
  obtain ⟨f, hf, T, tp, ht⟩ := dom.2 g gn
  obtain ⟨B, hb, F, ff, cover⟩ := base.2 T tp
  obtain ⟨D, hD⟩ := KP.intersection_exists_d K F ω
  have dw : M.MemberSubset D ω := fun x hx => ((hD x).mp hx).2
  obtain ⟨n, nw, dn⟩ := (fe_fin_iff_bound_l I h hw dw).mp (ZF.finite_subset_l I h ff (fun x hx => ((hD x).mp hx).1))
  obtain ⟨k, kb, nk, high⟩ := large B hb f hf n nw
  have kw := (base.1 B hb).1 k kb
  have kt : M.mem k T := (cover k kb).resolve_right (fun kf =>
    KP.mem_irrefl_d K k ((o.mem kw).transitive n nk k (dn k ((hD k).mpr ⟨kf, kw⟩))))
  obtain ⟨_, a, b, ka, kb, ab⟩ := (ht k).mp kt
  have ba := high b a kb ka
  exact (ab.elim (fun ab => KP.mem_irrefl_d K a ((o.mem (((hN g).mp gn).output_mem_of_pairMember ka)).transitive b ba a ab))
    (fun e => KP.mem_irrefl_d K b (e ▸ ba)))

end YesMetaZFC.SetTheory.Combinatorics
