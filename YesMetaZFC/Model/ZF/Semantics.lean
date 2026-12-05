import YesMetaZFC.Model.ZF.Rank
import YesMetaZFC.Model.Zermelo.Project

/-! # 纯隶属公式在树类中的解释

对象等号沿用树模型的双模拟，量词在同一个类中取值。查询保存原始有类型
的公式及其全部参数；在不同累积层中解释时只更换量词域。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory
universe u v
attribute [local implicit_reducible] SetTheory.signature

abbrev rk_alg (D : V.{u} → Prop) : Sem_algebra.{0,0,0, u+1, u+1} ℒ :=
  { Zermelo.algebra with
    disj := fun p q ρ => p ρ ∨ q ρ
    all := fun _ p ρ => ∀ x, D x → p (ρ.pushBound x)
    ex := fun _ p ρ => ∃ x, D x ∧ p (ρ.pushBound x) }

abbrev rk_sat (D : V.{u} → Prop) {b f} (φ : FirstOrder.Formula ℒ b f)
    (ρ : Zermelo.Env.{u} b f) := (rk_alg D).fm φ ρ

theorem rk_tm (D : V.{u} → Prop) {b f s} (t : FirstOrder.Term ℒ b f s) (ρ : Zermelo.Env.{u} b f) :
    (rk_alg D).tm t ρ = t.eval ρ := by
  cases t with
  | bvar _ | fvar _ => rfl
  | app f _ => nomatch f

theorem rk_sat_congr {D E : V.{u} → Prop} (d : ∀ x, D x ↔ E x) {b f}
    (φ : FirstOrder.Formula ℒ b f) {ρ τ : Zermelo.Env.{u} b f} (e : Env_rel ρ τ) :
    rk_sat D φ ρ ↔ rk_sat E φ τ := by
  have term {b f s} {ρ τ : Zermelo.Env.{u} b f} (e : Env_rel ρ τ) (t : FirstOrder.Term ℒ b f s) :
      V.eq ((rk_alg D).tm t ρ) ((rk_alg E).tm t τ) := by
    rw [rk_tm, rk_tm]; exact tm_congr t e
  induction φ with
  | falsum | truth => exact Iff.rfl
  | equal t s => exact V.eq_congr (term e t) (term e s)
  | rel r ts =>
    exact match r, ts with
    | .membership, .cons t (.cons s .nil) => V.mem_congr (term e t) (term e s)
  | neg _ ih => exact not_congr (ih e)
  | conj _ _ ih ik => exact and_congr (ih e) (ik e)
  | disj _ _ ih ik => exact or_congr (ih e) (ik e)
  | imp _ _ ih ik => exact imp_congr (ih e) (ik e)
  | iff _ _ ih ik => exact st_iff_congr (ih e) (ik e)
  | forallE _ _ ih =>
    exact ⟨fun h x hx => (ih (env_push e (V.eq_refl x))).mp (h x ((d x).mpr hx)),
      fun h x hx => (ih (env_push e (V.eq_refl x))).mpr (h x ((d x).mp hx))⟩
  | existsE _ _ ih =>
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (d x).mp hx, (ih (env_push e (V.eq_refl x))).mp h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, (d x).mpr hx, (ih (env_push e (V.eq_refl x))).mpr h⟩⟩

structure Query (α : Type v) where
  ctx : SortContext ℒ
  body : FirstOrder.Formula ℒ (.set :: ctx) []
  param : ∀ {s}, Variable ctx s → α

namespace Query
def map {α : Type u} {β : Type v} (q : Query α) (f : α → β) : Query β :=
  ⟨q.ctx, q.body, fun i => f (q.param i)⟩

def holds (q : Query V.{u}) (D : V.{u} → Prop) (x : V.{u}) : Prop :=
  rk_sat D q.body ((⟨q.param, FirstOrder.Assignment.empty⟩ : Zermelo.Env q.ctx []).pushBound x)

def bounded (q : Query V.{u}) (a : V.{u}) := ∀ {s} (i : Variable q.ctx s), q.param i ≼ a

theorem holds_congr (q : Query V.{u}) {D E : V.{u} → Prop}
    (d : ∀ z, D z ↔ E z) {x y : V.{u}} (e : V.eq x y) : q.holds D x ↔ q.holds E y :=
  rk_sat_congr d q.body (env_push (env_refl _) e)

/-- 有限参数逐项取树中的分支呈现，见证元组仅用于命题内的论证。 -/
private theorem tuple_rep {b : SortContext ℒ} {a : V.{u}}
    (p : ∀ {s}, Variable b s → V.{u}) (h : ∀ {s} (i : Variable b s), ∃ j, V.eq (p i) (a.elem j)) :
    ∃ f : ∀ {s}, Variable b s → a.idx, ∀ {s} (i : Variable b s), V.eq (p i) (a.elem (f i)) := by
  induction b with
| nil => exact ⟨(fun i => nomatch i), fun i => nomatch i⟩
  | cons s b ih =>
    obtain ⟨j, hj⟩ := h .here
    obtain ⟨f, hf⟩ := ih (fun i => p (.there i)) (fun i => h (.there i))
    exact ⟨(fun i => match i with | .here => j | .there i => f i),
      fun i => match i with | .here => hj | .there i => hf i⟩

theorem bounded_rep (em : EM) {q : Query V.{u}} {g : V.{u}} (h : q.bounded g) :
    ∃ k : Query (rk_level (V.succ g)).idx, ∀ D y,
      q.holds D y ↔ (k.map (rk_level (V.succ g)).elem).holds D y := by
  let a := rk_level (V.succ g)
  have hp {s} (i : Variable q.ctx s) : q.param i ∈ a :=
    (rk_level_mem em _ _).mpr ⟨.inr ⟨⟩, h i⟩
  obtain ⟨f, hf⟩ := tuple_rep q.param (fun i => em_dn em (hp i))
  refine ⟨⟨q.ctx, q.body, f⟩, fun D y => rk_sat_congr (fun _ => Iff.rfl) q.body ?_⟩
  apply env_push (x := y) (y := y) _ (V.eq_refl y)
  exact ⟨hf, fun i => nomatch i⟩

/-- 有限环境与一个给定集合在同一初段内有共同秩界。 -/
theorem finite_bound (em : EM) {b : SortContext ℒ} (p : ∀ {s}, Variable b s → V.{u})
    {r a : V.{u}} (ha : a ≺ r) (h : ∀ {s} (i : Variable b s), p i ≺ r) :
    ∃ g, g ≺ r ∧ a ≼ g ∧ ∀ {s} (i : Variable b s), p i ≼ g := by
  induction b with
| nil => exact ⟨a, ha, rk_refl _, fun i => nomatch i⟩
  | cons s b ih =>
    obtain ⟨g, hg, hag, hp⟩ := ih (fun i => p (.there i)) (fun i => h (.there i))
    rcases em (p .here ≼ g) with he | hn
    · exact ⟨g, hg, hag, fun i => match i with | .here => he | .there j => hp j⟩
    · have he := rk_weaken (rk_not_le em hn)
      exact ⟨p .here, h .here, rk_trans hag he,
        fun i => match i with | .here => rk_refl _ | .there j => rk_trans (hp j) he⟩

end Query
end YesMetaZFC.Model.RankModel
