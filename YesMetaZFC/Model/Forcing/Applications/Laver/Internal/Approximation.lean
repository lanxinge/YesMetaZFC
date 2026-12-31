import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Spectrum

/-! # 内部可数近似与商扩张的函数恢复 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel
variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
variable {I : kpair_convention_l.Interpretation M} {ω J F D : M.Domain}

theoremₛ small_family_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (D : M.Domain) :
    ∃ H, (∀ a, M.mem a H ↔ a ⊑ D ∧ M.CardinalLessOrEqual I a ω) ∧
      Lc_batches_d I ω H ∧ ∀ i, M.mem i D → ∃ a, M.mem a H ∧ M.mem i a := by
  have h := ZFC.models_zf_l Z
  letₛ H := ⟪a ∈ 𝒫(D) | Formula.satisfies_cardinalLessOrEqual_iff(a, ω)⟫ using I
  refine ⟨H, hH, ?_, ?_⟩
  · intro V sub c
    letₛ Y := ⟪⋃V⟫
    have small := ZFC.countable_union_l I Z o c hY
      (fun a m => ((hH a).mp (sub a m)).2)
    have le : Y ⊑ D := by
      intro i m
      obtain ⟨a, n, e⟩ := (hY i).mp m
      exact ((hH a).mp (sub a n)).1 i e
    exact ⟨Y, (hH Y).mpr ⟨le, small⟩, fun a ha i hi => (hY i).mpr ⟨a, ha, hi⟩⟩
  · intro i m
    letₛ S := ⟪{i}⟫
    obtain ⟨e, n, _⟩ := o.1.1
    have sf := ZF.finite_insert_l I h o (ZF.finite_empty_l I h o n) (a := i) (Y := S)
      (fun x => (hS x).trans (or_iff_right (n x)).symm)
    exact ⟨S, (hH S).mpr ⟨fun j l => ((hS j).mp l).symm ▸ m,
      ZF.finite_countable_l I h o sf⟩, (hS i).mpr rfl⟩

namespace View
variable (L : View I ω J F B)
include L

/-- 对任意内部集合 D 的矩阵，所有地面可数限制稠密可读就能读出整张旧表。 -/
theoremₛ approximation_l (row : Lv_rows_d M B D X C p)
    (h : ∀ a, a ⊑ D → M.CardinalLessOrEqual I a ω → Lv_old_d M B C p a) :
    Lv_old_d M B C p D := by
  obtain ⟨H, all, batch, cover⟩ := small_family_l L.zfc I L.nat_l D
  intro Q q sub
  apply Classical.byContradiction
  intro miss
  apply L.no_gap_l (X := X) (C := C) (p := Q) batch cover
  refine ⟨row.mono q sub, ?_, fun R r v d => miss ⟨R, r, v, d⟩⟩
  intro a m S s u
  obtain ⟨v, c⟩ := (all a).mp m
  exact h a v c S s (sub_trans_l u sub)

end View

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 包括外部非标准情形，扩张的自然数集仍是整个地面自然数集的规范像。 -/
theoremₛ omega_l (o : M.IsOmega ω) : (E).IsOmega (e ω) := by
  have z' := W.zf
  apply image_omega_l (N := E) (hEN := z'.1) e W.inj W.full z
    (internal_foundation_l W.cond z W.generic) o
  intro T
  letₛ D := ⟪x ∈ (e ω) | x ∉ T⟫ via z'
  exact ⟨D, hD⟩

/-- 任意扩张函数 f : e D → e X 在每个地面可数子域上有旧限制图，
则 f 自身是地面图的规范像。子域及其可数性完全在 M 内量化。 -/
theoremₛ function_approx_l (L : View I ω J F B) {f : (E).Domain}
    (h : (E).IsSetFunctionFromTo (K') f (e D) (e X))
    (old : ∀ a, a ⊑ D → M.CardinalLessOrEqual I a ω →
      ∃ g, (E).IsRestrictionOf (K') (e g) f (e a)) :
    ∃ g, e g = f := by
  obtain ⟨H, all, batch, cover⟩ := small_family_l L.zfc I L.nat_l D
  obtain ⟨Y, P, r⟩ := W.read_l (fn0_of_function_l (ZF.modelsKP W.zf) h)
  apply Classical.byContradiction
  intro n
  have cuts : Cuts_l M (N := E) (K') e H f :=
    ⟨fun a m => old a ((all a).mp m).1 ((all a).mp m).2, n⟩
  obtain ⟨Q, _, _, v⟩ := (W.gap_iff_l r (fun a m => ((all a).mp m).1)).mp cuts
  exact L.no_gap_l batch cover v

end World

end YesMetaZFC.Model.Forcing.Internal.Laver
