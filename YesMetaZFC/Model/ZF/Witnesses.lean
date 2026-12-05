import YesMetaZFC.Model.ZF.Materialize

/-! # 任意纯公式族的收集

若每个高度都可达，给输入树的每条分支计算最小见证秩的上界；
否则在第一个不可达高度处，用同一个有限参数界一次限制全部输入的最小见证秩。
两种情形解释的是同一个类 rk_domain。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory
universe u
attribute [local implicit_reducible] SetTheory.signature

theorem rk_witnesses (em : EM) {b : SortContext ℒ} (φ : FirstOrder.Formula ℒ (.set :: .set :: b) [])
    (ρ : Zermelo.Env.{u} b []) (hp : ∀ {s} (i : Variable b s), rk_domain (ρ.boundVal i))
    (a : V.{u}) (ha : rk_domain a)
    (h : ∀ x, x ∈ a → ∃ y, rk_domain y ∧ rk_sat rk_domain φ ((ρ.pushBound x).pushBound y)) :
    ∃ c, rk_domain c ∧ ∀ x, x ∈ a → ∃ y, y ∈ c ∧ rk_sat rk_domain φ ((ρ.pushBound x).pushBound y) := by
  let D := rk_domain.{u}
  rcases em (∃ r : V.{u}, ¬ rk_good r) with bad | none
  · obtain ⟨r, hr⟩ := rk_min_exists em bad
    have cut := rk_domain_cut em hr
    obtain ⟨g, hg, hag, hpg⟩ := Query.finite_bound em ρ.boundVal ((cut a).mp ha) (fun i => (cut _).mp (hp i))
    obtain ⟨t, ht, limit⟩ := rk_cut_bound em (r := r) (b := g) (fun reach => hr.1 (fun _ => ⟨g, hg, reach⟩))
    refine ⟨rk_level t, (cut _).mpr (rk_le_lt (rk_level_le em t) ht), fun x hx => ?_⟩
    let q : Query V.{u} := ⟨.set :: b, φ, (ρ.pushBound x).boundVal⟩
    have qb : q.bounded g := fun i => match i with
      | .here => rk_trans (rk_weaken (rk_mem em hx)) hag
      | .there j => hpg j
    have read (y : V.{u}) : q.holds (· ≺ r) y ↔ rk_sat D φ ((ρ.pushBound x).pushBound y) := by
      apply rk_sat_congr (fun z => (cut z).symm)
      apply env_push (x := y) (y := y) _ (V.eq_refl y)
      exact ⟨fun _ => V.eq_refl _, fun i => nomatch i⟩
    obtain ⟨z, hz, hs⟩ := h x hx
    obtain ⟨y, hy⟩ := rk_min_exists em (P := fun y => y ≺ r ∧ q.holds (· ≺ r) y)
      ⟨z, (cut z).mp hz, (read z).mpr hs⟩
    exact ⟨y, (rk_level_mem em t y).mpr (limit q y qb hy), (read y).mp hy.1.2⟩
  · have all (r : V.{u}) : rk_good r := em_dn em (fun hn => none ⟨r, hn⟩)
    let P (i : a.idx) (y : V.{u}) := rk_sat D φ ((ρ.pushBound (a.elem i)).pushBound y)
    obtain ⟨t, ht⟩ := rk_family_bound em P fun i => h _ (V.elem_mem a i)
    refine ⟨rk_level t, fun r _ => all r, fun x hx => ?_⟩
    obtain ⟨i, ei⟩ := em_dn em hx
    obtain ⟨y, hy, he⟩ := ht i
    exact ⟨y, (rk_level_mem em t y).mpr he, (rk_sat_congr (fun _ => Iff.rfl) φ
      (env_push (env_push (env_refl ρ) (V.eq_symm ei)) (V.eq_refl y))).mp hy⟩

end YesMetaZFC.Model.RankModel
