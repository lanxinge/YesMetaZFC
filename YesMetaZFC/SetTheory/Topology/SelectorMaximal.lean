import YesMetaZFC.SetTheory.Topology.SelectorIdeal
import YesMetaZFC.SetTheory.ChoiceMaximal

/-! # 极大正交选择器族 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 块互不相交，选择器在指标集与值域之间给出双射。 -/
theorem bl_selector_bij_l {ω P C D f W} (hC : Bl_seq_d I ω P C)
    (hf : Bl_selector_d I ω C D f) (hW : M.IsRangeOf I W f) :
    M.IsSetBijectionFromTo I f D W ∧ M.MemberSubset W ω ∧
      ∀ i, Bl_trace_d I C W i ↔ M.mem i D := by
  classical
  have hsub x (hx : M.mem x W) : M.mem x ω := by
    obtain ⟨i, hi⟩ := (hW x).mp hx
    obtain ⟨B, hb, hx⟩ := hf.2 i x hi
    exact (hC.2.1 i B hb).1 x hx
  have separate {i j x} (hi : Bl_point_d I C i x) (hj : Bl_point_d I C j x) : i = j := by
    obtain ⟨B, hb, hx⟩ := hi
    obtain ⟨E, he, hy⟩ := hj
    exact Classical.byContradiction fun hn => hC.2.2 i j B E hb he hn x hx hy
  have ht : M.IsSetFunctionFromTo I f D W := ⟨hf.1.1, hf.1.2.1, fun i hi => by
    obtain ⟨x, _, hx⟩ := hf.1.2.2 i hi
    exact ⟨x, (hW x).mpr ⟨i, hx⟩, hx⟩⟩
  refine ⟨⟨⟨ht, fun i j x hi hj => separate (hf.2 i x hi) (hf.2 j x hj)⟩,
    fun x hx => ((hW x).mp hx).imp fun i hi => ⟨ht.input_mem_of_pairMember hi, hi⟩⟩, hsub, fun i => ?_⟩
  constructor
  · rintro ⟨B, hb, x, hx, hw⟩
    obtain ⟨j, hj⟩ := (hW x).mp hw
    exact (separate ⟨B, hb, hx⟩ (hf.2 j x hj)).symm ▸ ht.input_mem_of_pairMember hj
  · intro hi
    obtain ⟨x, hx, hix⟩ := ht.2.2 i hi
    obtain ⟨B, hb, hxB⟩ := hf.2 i x hix
    exact ⟨B, hb, x, hxB, hx⟩

/-- 某个成员只在选择器定义域的有限多个块有迹时，与其值域正交。 -/
theorem bl_selector_trace_orth_l (Z : M.Models ZF) {ω C D f W a F} (hω : M.IsOmega ω)
    (hf : Bl_selector_d I ω C D f) (hW : M.IsRangeOf I W f)
    (hF : Finite_d I ω F) (cover : ∀ i, M.mem i D → Bl_trace_d I C a i → M.mem i F) :
    Fe_orth_d I ω W a := by
  obtain ⟨E, hE⟩ := KP.intersection_exists_d (ZF.modelsKP Z) D F
  obtain ⟨r, hr⟩ := ZF.exists_restriction Z I f E
  have ht := hr.isSetFunctionFromTo hf.1 (fun i hi => ((hE i).mp hi).1)
  obtain ⟨U, hU⟩ := ZF.exists_range_of_setFunction Z I ht.1 ht.2.1
  have gt : M.IsSetFunctionFromTo I r E U := ⟨ht.1, ht.2.1, fun i hi => by
    obtain ⟨x, _, hx⟩ := ht.2.2 i hi
    exact ⟨x, (hU x).mpr ⟨i, hx⟩, hx⟩⟩
  have ef := ZF.finite_subset_l I Z hF (fun x hx => ((hE x).mp hx).2)
  refine ⟨U, ZF.finite_image_l I Z hω ef gt (fun x hx => ((hU x).mp hx).imp fun i hi =>
    ⟨gt.input_mem_of_pairMember hi, hi⟩), fun x hx ha => ?_⟩
  obtain ⟨i, hi⟩ := (hW x).mp hx
  obtain ⟨B, hb, hxb⟩ := hf.2 i x hi
  have hid := hf.1.input_mem_of_pairMember hi
  exact (hU x).mpr ⟨i, (hr.2 i x).mpr ⟨(hE i).mpr ⟨hid, cover i hid ⟨B, hb, x, hxb, ha⟩⟩, hi⟩⟩

private set_predicate Bl_ad_select_d / bl_ad_select_m (ω C D L W) in M using I :=
  ⟪Bl_selector_range_d(ω, C, D, W) ∧ ∀ a ∈ L, Fe_orth_d(ω, W, a)⟫

/-- 取所有可用完整选择器之间的极大 AD 族，任何完整选择器都遇到新族或旧族。 -/
theorem bl_selector_max_l (Z : M.Models ZFC) {ω P C D L} (hC : Bl_seq_d I ω P C)
    (hi : ¬ Finite_d I ω D) :
    ∃ R, Fe_ad_d I ω R ∧
      (∀ W, M.mem W R → Bl_selector_range_d I ω C D W ∧ ∀ a, M.mem a L → Fe_orth_d I ω W a) ∧
      ∀ W, Bl_selector_range_d I ω C D W →
        (∃ a, M.mem a L ∧ ¬ Fe_orth_d I ω W a) ∨ (∃ a, M.mem a R ∧ ¬ Fe_orth_d I ω W a) := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have infinite W (hw : Bl_selector_range_d I ω C D W) : M.MemberSubset W ω ∧ ¬ Finite_d I ω W := by
    obtain ⟨f, hf, hr⟩ := hw
    obtain ⟨bf, sub, _⟩ := bl_selector_bij_l I hC hf hr
    refine ⟨sub, fun ⟨n, hn, r, hr⟩ => hi ?_⟩
    exact ⟨n, hn, ZF.exists_compositionInjection h I bf.1 hr⟩
  obtain ⟨P', hP⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 4 := {code := closedₛ (bl_ad_select_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C).push D).push L
  obtain ⟨X, hX⟩ := ZF.separation_exists_d h φ ρ P'
  have sel W : M.mem W X ↔ Bl_ad_select_d I ω C D L W := by
    have sat : φ.denote ρ W ↔ Bl_ad_select_d I ω C D L W := readₛ bl_ad_select_sat_l I h.1 ..
    exact (hX W).trans ((and_congr (hP W) sat).trans ⟨And.right, fun hx => ⟨(infinite W hx.1).1, hx⟩⟩)
  obtain ⟨P'', hP'⟩ := ZF.exists_powerSet h X
  let ψ : UnarySchema 1 := {code := closedₛ (fe_ad_m (𝒞 := 𝒞) (.bound 1) .newest)}
  obtain ⟨Q, hQ⟩ := ZF.separation_exists_d h ψ (⟨fun _ => ω, fun _ => ω⟩ : Env M 1) P''
  have ad A : M.mem A Q ↔ M.MemberSubset A X ∧ Fe_ad_d I ω A :=
    (hQ A).trans (and_congr (hP' A) (by exact readₛ fe_ad_sat_l I h.1 ..))
  obtain ⟨R, hr, max⟩ := ZFC.ch_max_subset_l I Z (X := X) (Q := Q)
    (fun A B hb sub => (ad A).mpr ⟨fun x hx => ((ad B).mp hb).1 x (sub x hx),
      fun x hx => ((ad B).mp hb).2.1 x (sub x hx),
      fun x hx y hy => ((ad B).mp hb).2.2 x (sub x hx) y (sub y hy)⟩)
    (fun A B ca hb => by
      have bound x (hx : M.mem x B) : M.mem x X := by
        obtain ⟨S, hs, hx⟩ := (hb x).mp hx
        exact ((ad S).mp (ca.1 S hs)).1 x hx
      refine (ad B).mpr ⟨bound, fun x hx => infinite x ((sel x).mp (bound x hx)).1, ?_⟩
      intro x hx y hy ne
      obtain ⟨S, hs, hx⟩ := (hb x).mp hx
      obtain ⟨T, ht, hy⟩ := (hb y).mp hy
      exact (ca.2 S hs T ht).elim (fun sub => ((ad T).mp (ca.1 T ht)).2.2 x (sub x hx) y hy ne)
        (fun sub => ((ad S).mp (ca.1 S hs)).2.2 x hx y (sub y hy) ne))
    (fun A ha => ((ad A).mp ha).1)
  obtain ⟨sub, hR⟩ := (ad R).mp hr
  refine ⟨R, hR, fun W hw => (sel W).mp (sub W hw), ?_⟩
  intro W hw
  apply Classical.byContradiction
  intro hn
  have old a (ha : M.mem a L) : Fe_orth_d I ω W a := Classical.byContradiction (fun h => hn (Or.inl ⟨a, ha, h⟩))
  have new a (ha : M.mem a R) : Fe_orth_d I ω W a := Classical.byContradiction (fun h => hn (Or.inr ⟨a, ha, h⟩))
  obtain ⟨T, hT⟩ := KP.exists_insert K R W
  have hTQ : M.mem T Q := by
    refine (ad T).mpr ⟨fun x hx => ((hT x).mp hx).elim (sub x) (fun e => e.symm ▸ (sel W).mpr ⟨hw, old⟩),
      fun x hx => ((hT x).mp hx).elim (hR.1 x) (fun e => e.symm ▸ infinite W hw), ?_⟩
    intro A ha B hb ne
    rcases (hT A).mp ha with ha | rfl <;> rcases (hT B).mp hb with hb | rfl
    · balance [hR.2]
    · exact fe_orth_symm_l I (new A ha)
    · exact new B hb
    · exact (ne rfl).elim
  have hwr := max T hTQ (fun x hx => (hT x).mpr (Or.inl hx)) W ((hT W).mpr (Or.inr rfl))
  obtain ⟨F, hf, hf'⟩ := new W hwr
  exact (infinite W hw).2 (ZF.finite_subset_l I h hf (fun x hx => hf' x hx hx))

end YesMetaZFC.SetTheory.Topology
