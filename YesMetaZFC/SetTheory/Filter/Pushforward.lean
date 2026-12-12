import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Combinatorics.FinitePreimage

/-! # 内部滤子的函数推前与有限对一推前的自由性 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fi_push_d / fi_push_m (E f U V) in M using I :=
  ⟪∀ T, T ∈ V ↔ T ⊆ E ∧ ∃ B ∈ U, Fe_pull_d(f, T, B)⟫

set_predicate Fi_fiber_d / fi_fiber_m (f y A) in M using I :=
  ⟪∀ x, x ∈ A ↔ Formula.satisfies_orderedPairMem_iff(x, y, f)⟫

set_predicate Fi_finite_to_one_d / fi_finite_to_one_m (ω f) in M using I :=
  ⟪∀ y A, Fi_fiber_d(f, y, A) → finite_sat_l(ω, A)⟫

private set_predicate Fi_push_at_d / fi_push_at_m (f U T) in M using I :=
  ⟪∃ B ∈ U, Fe_pull_d(f, T, B)⟫

theorem fi_push_mem_l (h : M.Models ZF) {E f U V T B} (push : Fi_push_d I E f U V)
    (te : M.MemberSubset T E) (pre : Fe_pull_d I f T B) : M.mem T V ↔ M.mem B U := by
  refine ⟨fun ht => ?_, fun hb => (push T).mpr ⟨te, B, hb, pre⟩⟩
  obtain ⟨_, C, cu, pull⟩ := (push T).mp ht
  exact (h.1.eq_of_same_members C B (fun x => (pull x).trans (pre x).symm)) ▸ cu

/-- 对目标集的幂集按原像属于原滤子分离，得到内部推前滤子。 -/
theorem fi_push_l (h : M.Models ZF) {D E f U} (fn : M.IsSetFunctionFromTo I f D E)
    (hu : IsFilter_d D U) (proper : Proper_d U) : ∃ V, Fi_push_d I E f U V ∧ IsFilter_d E V ∧ Proper_d V := by
  let K := ZF.modelsKP h
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h E
  let φ : UnarySchema 2 := {code := closedₛ (fi_push_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push U
  obtain ⟨V, hV⟩ := ZF.separation_exists_d h φ ρ P
  have push : Fi_push_d I E f U V := fun T => (hV T).trans (and_congr (hP T) (by exact readₛ fi_push_at_sat_l I ..))
  refine ⟨V, push, ⟨fun T ht => ((push T).mp ht).1, ?_, ?_, ?_⟩, ?_⟩
  · exact (push E).mpr ⟨fun _ h => h, D, hu.2.1, fun x => ⟨fun hx => fn.2.2 x hx,
      fun ⟨y, _, xy⟩ => fn.input_mem_of_pairMember xy⟩⟩
  · intro T C ht tc ce
    obtain ⟨_, B, bu, pre⟩ := (push T).mp ht
    obtain ⟨A, hA⟩ := fe_pull_exists_l I h fn C
    have ad : M.MemberSubset A D := fun x hx => ((hA x).mp hx).elim fun y ⟨_, xy⟩ => fn.input_mem_of_pairMember xy
    exact (push C).mpr ⟨ce, A, hu.2.2.1 B A bu (fun x hx => (hA x).mpr
      (((pre x).mp hx).imp fun y ⟨hy, xy⟩ => ⟨tc y hy, xy⟩)) ad, hA⟩
  · intro T C ht hc
    obtain ⟨_, A, au, ta⟩ := (push T).mp ht
    obtain ⟨_, B, bu, cb⟩ := (push C).mp hc
    obtain ⟨W, hW⟩ := KP.intersection_exists_d K T C
    obtain ⟨D', hD⟩ := KP.intersection_exists_d K A B
    have pre : Fe_pull_d I f W D' := by
      intro x
      refine (hD x).trans ⟨?_, ?_⟩
      · rintro ⟨xa, xb⟩
        obtain ⟨y, yt, xy⟩ := (ta x).mp xa
        obtain ⟨z, zc, xz⟩ := (cb x).mp xb
        have e := fn.1.2 x y z xy xz
        exact ⟨y, (hW y).mpr ⟨yt, e.symm ▸ zc⟩, xy⟩
      · rintro ⟨y, yw, xy⟩
        exact ⟨(ta x).mpr ⟨y, ((hW y).mp yw).1, xy⟩, (cb x).mpr ⟨y, ((hW y).mp yw).2, xy⟩⟩
    exact ⟨W, (push W).mpr ⟨fun y hy => ((push T).mp ht).1 y ((hW y).mp hy).1, D', inter_mem_d hu au bu hD, pre⟩,
      fun y hy => ((hW y).mp hy).1, fun y hy => ((hW y).mp hy).2⟩
  · intro T ht
    obtain ⟨_, B, bu, pre⟩ := (push T).mp ht
    obtain ⟨x, hx⟩ := proper B bu
    exact ((pre x).mp hx).imp fun y hy => hy.1

/-- 超滤子的推前仍为超滤子，由目标集互补对的原像二择得到。 -/
theorem fi_push_ultra_l (h : M.Models ZF) {D E f U} (fn : M.IsSetFunctionFromTo I f D E)
    (hu : Maximal_d D U) : ∃ V, Fi_push_d I E f U V ∧ Maximal_d E V := by
  let K := ZF.modelsKP h
  obtain ⟨V, push, filt, proper⟩ := fi_push_l I h fn hu.1 hu.2.1
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h D
  refine ⟨V, push, maximal_of_decides_d K filt proper fun T C te hC => ?_⟩
  obtain ⟨B, hB⟩ := fe_pull_exists_l I h fn T
  obtain ⟨A, hA⟩ := KP.difference_exists_d K B D
  have bd : M.MemberSubset B D := fun x hx => ((hB x).mp hx).elim fun y ⟨_, xy⟩ => fn.input_mem_of_pairMember xy
  rcases maximal_decides_d K hP hu bd hA with bu | au
  · exact Or.inl ((push T).mpr ⟨te, B, bu, hB⟩)
  · refine Or.inr ((push C).mpr ⟨fun x hx => ((hC x).mp hx).1, A, au, fun x => ?_⟩)
    constructor
    · intro hx
      obtain ⟨y, ye, xy⟩ := fn.2.2 x ((hA x).mp hx).1
      exact ⟨y, (hC y).mpr ⟨ye, fun yt => ((hA x).mp hx).2 ((hB x).mpr ⟨y, yt, xy⟩)⟩, xy⟩
    · rintro ⟨y, yc, xy⟩
      exact (hA x).mpr ⟨fn.input_mem_of_pairMember xy, fun xb => by
        obtain ⟨z, zt, xz⟩ := (hB x).mp xb
        exact ((hC y).mp yc).2 (fn.1.2 x z y xz xy ▸ zt)⟩

private set_predicate Fi_finite_pull_d / fi_finite_pull_m (ω f T) in M using I :=
  ⟪∀ A, Fe_pull_d(f, T, A) → finite_sat_l(ω, A)⟫

theorem fi_finite_pull_l (h : M.Models ZF) {ω D E f T} (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I f D E) (fib : Fi_finite_to_one_d I ω f) (fin : Finite_d I ω T) :
    Fi_finite_pull_d I ω f T := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ (fi_finite_pull_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push f
  have sat T : φ.denote ρ T ↔ Fi_finite_pull_d I ω f T := readₛ fi_finite_pull_sat_l I h.1 ..
  apply (sat T).mp (ZF.finite_ind_l I h hw φ ρ ?_ ?_ T fin)
  · intro O hO
    exact (sat O).mpr (fun A ha => ZF.finite_empty_l I h hw (fun x hx =>
      ((ha x).mp hx).elim fun y hy => hO y hy.1))
  · intro S a T _ ih add
    refine (sat T).mpr (fun A ha => ?_)
    obtain ⟨B, hB⟩ := fe_pull_exists_l I h fn S
    obtain ⟨Z, hZ⟩ := KP.exists_singleton K a
    obtain ⟨C, hC⟩ := fe_pull_exists_l I h fn Z
    have cf : Fi_fiber_d I f a C := fun x => (hC x).trans ⟨fun ⟨y, hy, xy⟩ => ((hZ y).mp hy) ▸ xy,
      fun xa => ⟨a, (hZ a).mpr rfl, xa⟩⟩
    refine ZF.finite_union_l I h hw ((sat S).mp ih B hB) (fib a C cf) (fun x => (ha x).trans ⟨?_, ?_⟩)
    · rintro ⟨y, yt, xy⟩
      exact ((add y).mp yt).elim (fun ys => Or.inl ((hB x).mpr ⟨y, ys, xy⟩)) (fun e => Or.inr ((cf x).mpr (e ▸ xy)))
    · rintro (xb | xc)
      · obtain ⟨y, ys, xy⟩ := (hB x).mp xb
        exact ⟨y, (add y).mpr (Or.inl ys), xy⟩
      · exact ⟨a, (add a).mpr (Or.inr rfl), (cf x).mp xc⟩

theorem fi_push_free_l (h : M.Models ZF) {ω E f U V T} (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I f ω E) (fib : Fi_finite_to_one_d I ω f) (push : Fi_push_d I E f U V)
    (free : ∀ T, Finite_d I ω T → ¬ M.mem T U) (fin : Finite_d I ω T) : ¬ M.mem T V := by
  intro ht
  obtain ⟨_, B, bu, pre⟩ := (push T).mp ht
  balance [free, fi_finite_pull_l]

end YesMetaZFC.SetTheory.FilterZF
