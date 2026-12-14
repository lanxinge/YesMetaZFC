import YesMetaZFC.SetTheory.InnerModel.OD.Minimum
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 最小序数代表导出的 OD 全局良序

比较各对象的最小代码；每个非空 OD 集合有最小元，严格初段由有界代码的
实际像集得到。该定义在背景模型中计算，不声称 HOD 内部重算得到同一关系。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Od_lt_d / od_lt_m (x y) in M using I :=
  ⟪∃ q r, Od_min_d(q, x) ∧ Od_min_d(r, y) ∧ q ∈ r⟫

theoremₛ od_lt_irrefl_l (hZF : M.Models ZF) (x : M.Domain) : ¬ Od_lt_d I x x := by
  rintro ⟨q, r, hq, hr, hqr⟩
  have eq := od_min_unique_l I hZF hq hr; subst r
  balance [KP.mem_irrefl_d, ZF.modelsKP]

theoremₛ od_lt_trans_l (hZF) {x y z}
    (h : Od_lt_d I x y) (g : Od_lt_d I y z) : Od_lt_d I x z := by
  obtain_dep ⟨q, r, hq, hr, hqr⟩ := h
  obtain_dep ⟨s, t, hs, ht, hst⟩ := g
  have eq := od_min_unique_l I hZF hr hs; subst s
  exact ⟨q, t, hq, ht, (od_eval_ordinal_l I hZF ht.1).transitive r hst q hqr⟩

theoremₛ od_lt_compare_l (hZF) {x y} (hx : Od_d x) (hy : Od_d y) :
    x = y ∨ Od_lt_d I x y ∨ Od_lt_d I y x := by
  obtain ⟨q, hq⟩ := od_min_exists_l I hZF hx
  obtain ⟨r, hr⟩ := od_min_exists_l I hZF hy
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (od_eval_ordinal_l I hZF hq.1) (od_eval_ordinal_l I hZF hr.1) with he | hqr | hrq
  · have eq := he; subst r
    exact Or.inl (od_min_injective_l I hZF hq hr)
  · exact Or.inr (Or.inl ⟨q, r, hq, hr, hqr⟩)
  · exact Or.inr (Or.inr ⟨r, q, hr, hq, hrq⟩)

theoremₛ od_lt_least_l (hZF) {A}
    (hA : ∀ x, M.mem x A → Od_d x) (hn : ∃ x, M.mem x A) :
    ∃ x, M.mem x A ∧ ∀ y, M.mem y A → x = y ∨ Od_lt_d I x y := by
  obtain_dep ⟨x, hx, q, hq, hm⟩ := od_pick_exists_l I hZF (hn.imp fun x hx => ⟨hx, hA x hx⟩)
  have hmin : Od_min_d I q x := ⟨hq, fun r hr he => hm r hr x hx he⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨r, hr⟩ := od_min_exists_l I hZF (hA y hy)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (od_eval_ordinal_l I hZF hq) (od_eval_ordinal_l I hZF hr.1) with he | hqr | hrq
  · have eq := he; subst r
    exact Or.inl (od_min_injective_l I hZF hmin hr)
  · exact Or.inr ⟨q, r, hmin, hr, hqr⟩
  · exact (hm r hrq y hy hr.1).elim

/-- 初段是小于当前最小代码的合法最小代码之像，故在背景模型中是集合。 -/
theoremₛ od_lt_initial_l (hZF) .. (hx) :
    ∃ A, ∀ y, M.mem y A ↔ Od_lt_d I y x := by
  obtain ⟨q, hq⟩ := od_min_exists_l I hZF hx
  obtainₛ D, hD := ⟪r ∈ q | ∃ y, Od_min_d(r, y)⟫ using I
  obtainₛ A, hA := ⟪r ∈ D ↦ y | Od_min_d(r, y)⟫
  case unique => exact fun _ _ _ _ h g => od_min_injective_l I hZF h g
  refine ⟨A, fun y => (hA y).trans ?_⟩
  constructor
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, q, hy, hq, ((hD r).mp hr).1⟩
  · rintro ⟨r, t, hr, ht, hrt⟩
    have eq := od_min_unique_l I hZF ht hq; subst t
    exact ⟨r, (hD r).mpr ⟨hrt, y, hr⟩, hr⟩

end YesMetaZFC.SetTheory.InnerModel
