import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Lengths
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 以旧图幂集作参数的扩张公式 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel

/-- 地模型中 κ × X 的全幂集。它的规范像只包含旧图。 -/
set_predicate Lf_pool_d[M] / lf_pool_m (κ X A) in M :=
  ⟪∀ g, g ∈ A ↔ ∀ v ∈ g, ∃ i ∈ κ, ∃ y ∈ X, kpair_sat_l(v, i, y)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 在扩张中读这个公式，A 是旧幂集的规范像，不能在扩张中重新取幂集。 -/
set_predicate Lf_body_d / lf_body_m (κ X A) bound in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f, κ, X) ∧ f ∉ A ∧
    ∀ d ∈ κ, ∃ g ∈ A, Formula.satisfies_isRestriction_iff(g, f, d)⟫

variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
variable {A : M.Domain}

theoremₛ pool_exists_l (z : M.Models ZF) (κ X : M.Domain) : ∃ A, Lf_pool_d M κ X A := by
  letₛ P := ⟪κ × X⟫ using K
  letₛ A := ⟪𝒫(P)⟫
  exact ⟨A, fun g => (hA g).trans
    ⟨fun sub v m => (hP v).mp (sub v m), fun h v m => (hP v).mpr (h v m)⟩⟩

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

theoremₛ pool_mem_l (a : Lf_pool_d M κ X A) {f : (E).Domain}
    (h : Fn0_d (M := E) (e κ) (e X) f) {g} (sub : (E).MemberSubset (e g) f) :
    e g ∈ e A := by
  apply (W.member_l _ _).mp
  apply (a g).mpr
  intro v m
  obtain ⟨i, hi, x, hx, c⟩ := h.1 (e v) (sub _ ((W.member_l _ _).mp m))
  obtain ⟨j, y, k, rfl, rfl⟩ := image_kpair_pull_l (ZF.modelsKP z) W.zf.1 e W.inj W.full c
  exact ⟨j, (W.member_l _ _).mpr hi, y, (W.member_l _ _).mpr hx, k⟩

theoremₛ pool_iff_l (a : Lf_pool_d M κ X A) :
    Lf_body_d (K') (e κ) (e X) (e A) ↔
      ∃ f, Fn0_d (M := E) (e κ) (e X) f ∧ Cuts_l M (N := E) (K') e κ f := by
  constructor
  · rintro ⟨f, h, n, old⟩
    have fn := fn0_of_function_l (ZF.modelsKP W.zf) h
    refine ⟨f, fn, ?_, ?_⟩
    · intro d m
      obtain ⟨g, y, s⟩ := old _ ((W.member_l _ _).mp m)
      obtain ⟨v, _, rfl⟩ := (W.full _ _).mp y
      exact ⟨v, s⟩
    · rintro ⟨g, rfl⟩
      exact n (W.pool_mem_l a fn (fun _ y => y))
  · rintro ⟨f, h, old, n⟩
    refine ⟨f, fn0_function_l (ZF.modelsKP W.zf) h, ?_, ?_⟩
    · intro m
      obtain ⟨g, _, y⟩ := (W.full _ _).mp m
      exact n ⟨g, y⟩
    · intro v hv
      obtain ⟨d, m, rfl⟩ := (W.full _ _).mp hv
      obtain ⟨g, s⟩ := old d m
      refine ⟨e g, W.pool_mem_l a h ?_, s⟩
      intro x hx
      obtain ⟨i, y, xy⟩ := s.1 x hx
      obtain ⟨q, u, k⟩ := ((s.2 i y).mp ⟨x, xy, hx⟩).2
      exact (K').unique u xy ▸ k

/-- 上界允许任意地面序数值域，定义域只要求是地面序数。 -/
theoremₛ body_upper_l {I : kpair_convention_l.Interpretation M} {ω J F}
    (L : View I ω J F B) (domain : M.IsOrdinal κ)
    (ord : M.IsOrdinal X) (a : Lf_pool_d M κ X A)
    (body : Lf_body_d (K') (e κ) (e X) (e A)) : M.IsCofinality I ω κ := by
  obtain ⟨f, h, c⟩ := (W.pool_iff_l a).mp body
  exact (L.generic_length_l W.order W.generic domain).mp ⟨f, W.fresh_iff_l.mpr ⟨⟨X, ord, h⟩, c⟩⟩

theoremₛ body_lower_l {I : kpair_convention_l.Interpretation M} {ω J F}
    (L : View I ω J F B) (cf : M.IsCofinality I ω κ) (sub : ω ⊑ X) (a : Lf_pool_d M κ X A) :
    Lf_body_d (K') (e κ) (e X) (e A) := by
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain ⟨C, h⟩ := L.cofinal_branch_l W.inB cf
  obtain ⟨f, read⟩ := W.realize_l h.1 W.chosen
  have cuts := (W.cuts_iff_l read seq.isLimitOrdinal.1).mpr ⟨b, W.chosen, sub_refl_l _, h⟩
  refine (W.pool_iff_l a).mpr ⟨f, ?_, cuts⟩
  have fn := fn0_function_l (ZF.modelsKP W.zf) read.fn
  refine fn0_of_function_l (ZF.modelsKP W.zf) ⟨fn.1, fn.2.1, ?_⟩
  intro i hi
  obtain ⟨y, w, v⟩ := fn.2.2 i hi
  obtain ⟨x, xw, rfl⟩ := (W.full _ _).mp w
  exact ⟨e x, (W.member_l _ _).mp (sub _ xw), v⟩

end World

end YesMetaZFC.Model.Forcing.Internal.Laver
