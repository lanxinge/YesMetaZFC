import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.FunctionSpaceConstruction

/-! # 可数交的最小元与平稳集

在正则不可数基数上，若平稳多点都是由更早编号的可数族取交得到的
最小元，则压低引理给出一个共同的有界编号段。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω δ μ P T S e L : M.Domain}
namespace Ideal

/-- 在给定序数以下没有公共点，而该序数本身是公共点。 -/
set_predicate Oc_first_meet_d / oc_first_meet_m (κ F) in M :=
  ⟪(∀ i x, rd_entry0_sat_l(i,x,F) → κ ∈ x) ∧
    ¬ ∃ z ∈ κ, ∀ i x, rd_entry0_sat_l(i,x,F) → z ∈ x⟫

/-- 同一子族的可数交可以分别以 L 中平稳多点为最小元。 -/
set_predicate Oc_separating_d / oc_separating_m (ω δ L T) in M :=
  ⟪∃ S, Oc_stationary_d(δ,S) ∧ S ⊆ L ∧ ∀ κ ∈ S, ∃ F, Fn0_d(ω,T,F) ∧ Oc_first_meet_d(κ,F)⟫

private set_predicate Oc_codes_below_d / oc_codes_below_m (ω P e κ γ) in M :=
  ⟪γ ∈ κ ∧ ∃ F, Fn0_d(ω,P,F) ∧ Oc_first_meet_d(κ,F) ∧
    ∀ i x, rd_entry0_sat_l(i,x,F) → ∃ a ∈ γ, rd_entry0_sat_l(x,a,e)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
include hw wd reg

private theoremₛ oc_press_codes_l {β} (stat : Oc_stationary_d δ S) (sl : M.MemberSubset S L)
    (num : M.IsSetInjectionFromTo I e P β)
    (early : ∀ κ, M.mem κ S → ∃ γ, M.mem γ β ∧ Oc_codes_below_d ω P e κ γ) :
    ∃ γ T, M.mem γ β ∧ M.MemberSubset T P ∧ M.CardinalLessOrEqual I T γ ∧ Oc_separating_d ω δ L T := by
  let φ : BinarySchema 3 := {code := closedₛ oc_codes_below_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨fun i => [ω,P,e].get i, fun _ => ω⟩
  have sat a b : φ.denote ρ a b ↔ Oc_codes_below_d ω P e a b := readₛ oc_codes_below_sat_l Z.1 ..
  obtain_dep ⟨f, ff, choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := S) (Y := β) (by
    intro a ha
    obtain_dep ⟨b, hb, h⟩ := early a ha
    exact ⟨b, hb, (sat a b).mpr h⟩)
  obtain_dep ⟨J, ideal⟩ := ns_ideal_exists_l Z δ
  have norm := ns_normal_l I C hw wd reg ideal
  have down a b (ab : Rd_entry_d a b f) := ((sat a b).mp (choose a b ab)).1
  have code : Fn0_d S δ f := (fn0_of_function_l k ff).retarget_l fun a b ab =>
    reg.isCardinal.1.transitive a (stat.1 a (ff.input_mem_of_pairMember ab)) b (down a b ab)
  obtain_dep ⟨γ, S', _, pos, fiber⟩ := norm S f ((ns_pos_iff_stationary_l ideal S).mpr stat)
    code (fun a b _ => down a b)
  have stat' := (ns_pos_iff_stationary_l ideal S').mp pos
  obtain_dep ⟨a, ah, _⟩ := stat'.2 δ (oc_self_club_l reg.isLimitOrdinal)
  have gd := ff.output_mem_of_pairMember ((fiber a).mp ah).2
  obtainₛ T, read := ⟪x ∈ P | ∃ i ∈ γ, rd_entry0_sat_l(x, i, e)⟫ via₀ k
  have sub : M.MemberSubset T P := fun x xt => ((read x).mp xt).1
  obtainₛ g, part := ⟪e ↾ T⟫ using I
  have fn := part.isSetFunctionFromTo num.1 sub
  have small : M.CardinalLessOrEqual I T γ := by
    refine ⟨g, ⟨fn.1, fn.2.1, fun x xt => ?_⟩, fun x y i xi yi =>
      num.2 x y i ((part.2 x i).mp xi).2 ((part.2 y i).mp yi).2⟩
    obtain_dep ⟨i, ig, xi⟩ := ((read x).mp xt).2
    exact ⟨i, ig, (part.2 x i).mpr ⟨xt, xi⟩⟩
  refine ⟨γ, T, gd, sub, small, S', stat', fun a ha => sl a ((fiber a).mp ha).1, ?_⟩
  intro a aS
  obtain_dep ⟨_, F, fn, first, code⟩ := (sat a γ).mp (choose a γ ((fiber a).mp aS).2)
  exact ⟨F, fn.retarget_l fun i x ix => (read x).mpr ⟨(fn.bound_l ix).2, code i x ix⟩, first⟩

/-- 所有较早的编号都不能在可数交中首次命中这个点。 -/
def Oc_repeat_d (ω P e κ : M.Domain) : Prop :=
  ∀ F, Fn0_d ω P F → (∃ γ, M.mem γ κ ∧ ∀ i x, Rd_entry_d i x F → ∃ a, M.mem a γ ∧ Rd_entry_d x a e) →
    ¬ Oc_first_meet_d κ F

theoremₛ oc_repeat_or_separating_l (low : M.MemberSubset L δ) (num : M.IsSetInjectionFromTo I e P δ) :
    (∃ D, Oc_club_d δ D ∧ ∀ κ, M.mem κ D → M.mem κ L → Oc_repeat_d ω P e κ) ∨
      ∃ γ T, M.mem γ δ ∧ M.MemberSubset T P ∧ M.CardinalLessOrEqual I T γ ∧ Oc_separating_d ω δ L T := by
  obtainₛ S, view := ⟪a ∈ L | ∃ b, Oc_codes_below_d(ω, P, e, a, b)⟫
  by_cases st : Oc_stationary_d δ S
  · refine .inr (oc_press_codes_l C hw wd reg st (fun a ha => ((view a).mp ha).1) num ?_)
    intro a ha
    obtain_dep ⟨ad, b, test⟩ := (view a).mp ha
    exact ⟨b, reg.isCardinal.1.transitive a (low a ad) b test.1, test⟩
  · left
    apply Classical.byContradiction
    intro no
    refine st ⟨fun a ha => low a ((view a).mp ha).1, fun D club => ?_⟩
    apply Classical.byContradiction
    intro avoid
    apply no
    refine ⟨D, club, fun a ha al F fn small first => ?_⟩
    obtain_dep ⟨b, ba, code⟩ := small
    exact avoid ⟨a, (view a).mpr ⟨al, b, ba, F, fn, first, code⟩, ha⟩

/-- 在一条固定尾段上再使用压低引理，从任意不可数共尾的编号界降到严格更小的界。 -/
private theoremₛ oc_shrink_l (md : M.mem μ δ) (num : M.IsSetInjectionFromTo I e P μ)
    (wide : ∀ f, Fn0_d ω μ f → ∃ γ, M.mem γ μ ∧ ∀ i x, Rd_entry_d i x f → M.mem x γ)
    (h : Oc_separating_d ω δ L P) :
    ∃ γ T, M.mem γ μ ∧ M.MemberSubset T P ∧ M.CardinalLessOrEqual I T γ ∧ Oc_separating_d ω δ L T := by
  obtain_dep ⟨S, st, sub, all⟩ := h
  obtain_dep ⟨D, cd, high⟩ := oc_tail_club_l k reg.isLimitOrdinal md
  obtainₛ R, meet := ⟪z ∈ S | z ∈ D⟫
  have sl : Oc_stationary_d δ R := by
    refine ⟨fun a al => st.1 a ((meet a).mp al).1, ?_⟩
    intro B cb
    obtain_dep ⟨E, ce, both⟩ := oc_inter_club_l I Z hw wd reg cd cb
    obtain_dep ⟨a, ha, ae⟩ := st.2 E ce
    exact ⟨a, (meet a).mpr ⟨ha, ((both a).mp ae).1⟩, ((both a).mp ae).2⟩
  apply oc_press_codes_l C hw wd reg sl (fun i h => sub i ((meet i).mp h).1) num
  intro a al
  obtain ⟨ha, ad⟩ := (meet a).mp al
  obtain_dep ⟨F, fn, first⟩ := all a ha
  obtainₛ g, fg, comp := ⟪e ∘ F⟫ via (fn0_function_l k fn), num.1
  obtain_dep ⟨γ, gm, bd⟩ := wide g (fn0_of_function_l k fg)
  refine ⟨γ, gm, (reg.isCardinal.1.mem (st.1 a ha)).transitive μ ((high a).mp ad).2 γ gm, F, fn, first, ?_⟩
  intro i x ix
  obtain_dep ⟨b, _, xb⟩ := num.1.2.2 x (fn.bound_l ix).2
  exact ⟨b, bd i b ((comp i b).mpr ⟨(fn.bound_l ix).1, x, ix, xb⟩), xb⟩

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M) in
private set_predicate Oc_weight_d / oc_weight_m (ω δ L P μ) in M using J :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(ω,μ) ∧ ∃ T, T ⊆ P ∧
    Formula.satisfies_cardinalLessOrEqual_iff(T,μ) ∧ Oc_separating_d(ω,δ,L,T)⟫

omit wd reg C in
private theoremₛ oc_bounded_l (z₀ : M.Models ZF)
    (lim : M.IsLimitOrdinal μ) (no : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP z₀)) ω μ)
    (f : M.Domain) (fn : Fn0_d ω μ f) :
    ∃ γ, M.mem γ μ ∧ ∀ i x, Rd_entry_d i x f → M.mem x γ := by
  let I₀ := kp_pair_l (ZF.modelsKP z₀)
  have ff := fn0_function_l (ZF.modelsKP z₀) fn
  obtainₛ A, ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset A μ := fun x hx => ((ran x).mp hx).elim fun _ ix => (fn.bound_l ix).2
  have fa : M.IsSetFunctionFromTo I₀ f ω A := ⟨ff.1, ff.2.1, fun i hi =>
    ((ff.2.1 i).mp hi).imp fun x ix => ⟨(ran x).mpr ⟨i, ix⟩, ix⟩⟩
  have size := ZF.ordinal_image_bound_l I₀ z₀ (hw.isOrdinal (ZF.modelsKP z₀))
    (ZF.exists_inclusionInjection z₀ I₀ (fun _ v => v)) fa
    (fun x hx => ((ran x).mp hx).imp fun _ ix => ⟨(fn.bound_l ix).1, ix⟩)
  apply Classical.byContradiction
  intro un
  apply no
  refine (ZF.cf_omega_countable_l I₀ z₀ hw).mpr ⟨A, ⟨lim, sub, fun z => ⟨?_, ?_⟩⟩, size⟩
  · intro zm
    apply Classical.byContradiction
    intro short
    obtain_dep ⟨t, tm, zt⟩ := lim.2.2 z zm
    refine un ⟨t, tm, fun i x ix => ?_⟩
    rcases lim.1.compare_eq_l z₀.1 (fn.bound_l ix).2 zm with eq | lt | gt
    · exact eq.symm ▸ zt
    · exact (lim.1.mem tm).transitive z zt x lt
    · exact (short ⟨x, (ran x).mpr ⟨i, ix⟩, gt⟩).elim
  · exact fun ⟨x, xa, zx⟩ => lim.1.transitive x (sub x xa) z zx

/-- 平稳分离的最小无限基数一定具有可数共尾度。 -/
theoremₛ Oc_separating_d.minimal_l (md) (inf : M.IsInfiniteCardinal I ω μ)
    (small : M.CardinalLessOrEqual I P μ) (h) :
    ∃ ν T, (ν = μ ∨ M.mem ν μ) ∧ M.IsInfiniteCardinal I ω ν ∧ M.IsCofinality I ω ν ∧
      M.MemberSubset T P ∧ M.CardinalLessOrEqual I T ν ∧ Oc_separating_d ω δ L T := by
  let φ : UnarySchema 4 := {
    code := closedₛ oc_weight_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,δ,L,P].get i, fun _ => ω⟩
  have sat b : φ.denote ρ b ↔ Oc_weight_d I ω δ L P b := readₛ oc_weight_sat_l I Z.1 ..
  have top := (sat μ).mpr ⟨inf.2, P, fun _ v => v, small, h⟩
  obtain_dep ⟨ν, ov, wt, least⟩ := ZF.ordinal_min_l Z φ ρ inf.1.1 top
  obtain_dep ⟨w, T, sub, ⟨f, ft⟩, sep⟩ := (sat ν).mp wt
  have vm : ν = μ ∨ M.mem ν μ := (KP.ordinal_trichotomy_l k ov inf.1.1).elim Or.inl
    (fun p => p.elim Or.inr (fun gt => (least μ gt top).elim))
  have iv : M.IsInfiniteCardinal I ω ν := by
    refine ⟨⟨ov, fun a av eq => ?_⟩, w⟩
    obtain_dep ⟨_, bij⟩ := eq.symm Z I
    obtain_dep ⟨_, wc⟩ := w
    exact least a av ((sat a).mpr ⟨ZF.exists_compositionInjection Z I wc bij.1, T, sub,
      ZF.exists_compositionInjection Z I ft bij.1, sep⟩)
  refine ⟨ν, T, vm, iv, ?_, sub, ⟨f, ft⟩, sep⟩
  apply Classical.byContradiction
  intro no
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) iv
  have vd := vm.elim (fun eq => eq.symm ▸ md) (reg.isCardinal.1.transitive μ md ν)
  obtain_dep ⟨γ, Q, gv, qt, ⟨_, qg⟩, sq⟩ :=
    oc_shrink_l C hw wd reg vd ft (oc_bounded_l hw Z lim no) sep
  have wv : M.mem ω ν := by
    rcases (ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I iv.1 iv.2 with eq | lt
    · have cf : M.IsCofinalSubset ν ν :=
        ⟨lim, fun _ h => h, fun x => ⟨lim.2.2 x, fun ⟨a, av, xa⟩ => ov.transitive a av x xa⟩⟩
      exact (no ((ZF.cf_omega_countable_l I Z hw).mpr
        ⟨ν, cf, ZF.exists_inclusionInjection Z I (eq ▸ fun _ t => t)⟩)).elim
    · exact lt
  obtain_dep ⟨b, bv, ib, ⟨_, gb⟩, _⟩ := ZF.common_cardinal_l I Z ov wv gv wv
  exact least b bv ((sat b).mpr ⟨ib.2, Q, fun x xq => sub x (qt x xq),
    ZF.exists_compositionInjection Z I qg gb, sq⟩)

omit C hw wd reg in
theoremₛ Oc_stationary_d.full_l (z : M.Models ZF) {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
    (r : M.IsRegularCardinal J δ) (h : Oc_stationary_d δ S) : M.Equinumerous J δ S := by
  apply Structure.Equinumerous.symm z J
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨b, bd, sm⟩ := ZF.ordinal_small_bound_l J z r.isCardinal.1
    ⟨ZF.exists_inclusionInjection z J h.1, no⟩
  obtain_dep ⟨a, ad, bound⟩ := (ZF.small_subset_bounded_l J z r h.1 bd sm).exists_bound
  obtain_dep ⟨L, club, tail⟩ := oc_tail_club_l (ZF.modelsKP z) r.isLimitOrdinal ad
  obtain_dep ⟨x, xs, xl⟩ := h.2 L club
  have ax := ((tail x).mp xl).2
  exact KP.mem_irrefl_d (ZF.modelsKP z) x ((bound x xs).elim (fun eq => eq.symm ▸ ax)
    ((r.isCardinal.1.mem (h.1 x xs)).transitive a ax x))

omit hw wd in
/-- 不同的最小元必来自不同的可数列。 -/
theoremₛ Oc_separating_d.size_l {F} (h : Oc_separating_d ω δ L T)
    (small : M.CardinalLessOrEqual I T μ) (space : M.IsFunctionSpace I F ω μ) :
    M.CardinalLessOrEqual I δ F := by
  obtain_dep ⟨S, st, _, hit⟩ := h
  obtainₛ G, seq := ⟪ω ⟶ T⟫ using I
  let φ : BinarySchema 0 := {code := closedₛ oc_first_meet_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have sat a f : φ.denote ρ a f ↔ Oc_first_meet_d a f := readₛ oc_first_meet_sat_l Z.1 ..
  obtain_dep ⟨p, fp, read⟩ := ZFC.uniformize_formula_l I C φ ρ (X := S) (Y := G) (by
    intro a ha
    obtain_dep ⟨f, fn, val⟩ := hit a ha
    exact ⟨f, (seq f).mpr (fn0_function_l k fn), (sat a f).mpr val⟩)
  have inj : M.IsSetInjectionFromTo I p S G := by
    refine ⟨fp, fun a b f af bf => ?_⟩
    have x := (sat a f).mp (read a f af)
    have y := (sat b f).mp (read b f bf)
    rcases reg.isCardinal.1.compare_eq_l Z.1 (st.1 _ (fp.input_mem_of_pairMember af))
        (st.1 _ (fp.input_mem_of_pairMember bf)) with eq | lt | gt
    · exact eq
    · exact (y.2 ⟨a, lt, x.1⟩).elim
    · exact (x.2 ⟨b, gt, y.1⟩).elim
  obtain_dep ⟨_, id'⟩ := Structure.Equinumerous.refl Z I ω
  obtain_dep ⟨_, tμ⟩ := small
  obtain_dep ⟨_, gf⟩ := ZF.exists_functionSpaceTransportInjection Z I seq space id' tμ
  obtain_dep ⟨_, ds⟩ := st.full_l Z I reg
  obtain_dep ⟨_, dg⟩ := ZF.exists_compositionInjection Z I ds.1 inj
  exact ZF.exists_compositionInjection Z I dg gf

end Ideal

end YesMetaZFC.SetTheory
