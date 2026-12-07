import YesMetaZFC.Model.Zermelo.Tree
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Zermelo.Project

section _merged_0_Rank
/-! # 集合树的高度与累积层

用树本身呈现其秩。比较两个秩只需把左树每个分支的高度控制在右树的某个
分支之下；不需要给这些分支同时挑选上界。记号 ≼、≺ 始终比较高度。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

noncomputable abbrev EM := ∀ p : Prop, p ∨ ¬p

theorem em_dn (em : EM) {p : Prop} (h : ¬¬p) : p := (em p).resolve_right h

noncomputable def rk_le : V.{u} → V.{u} → Prop
  | .sup _ f, b => ∀ i, ∃ j, rk_le (f i) (b.elem j)

noncomputable def rk_lt (a b : V.{u}) : Prop := ∃ j, rk_le a (b.elem j)

scoped infix:50 " ≼ " => rk_le
scoped infix:50 " ≺ " => rk_lt

theorem rk_le_iff {a b : V.{u}} : a ≼ b ↔ ∀ i, a.elem i ≺ b := by cases a; rfl

theorem rk_refl (a : V.{u}) : a ≼ a := by
  induction a with | sup _ f ih => exact fun i => ⟨i, ih i⟩

theorem rk_trans {a b c : V.{u}} (h : a ≼ b) (k : b ≼ c) : a ≼ c := by
  induction a generalizing b c with
  | sup _ f ih =>
    intro i
    obtain_dep ⟨j, hj⟩ := h i
    obtain_dep ⟨l, hl⟩ := rk_le_iff.mp k j
    exact ⟨l, ih i hj hl⟩

theorem rk_le_lt {a b c : V.{u}} (h : a ≼ b) (k : b ≺ c) : a ≺ c :=
  let ⟨j, hj⟩ := k; ⟨j, rk_trans h hj⟩

theorem rk_lt_le {a b c : V.{u}} (h : a ≺ b) (k : b ≼ c) : a ≺ c :=
  let ⟨j, hj⟩ := h; rk_le_lt hj (rk_le_iff.mp k j)

theorem rk_child (a : V.{u}) (i : a.idx) : a.elem i ≺ a := ⟨i, rk_refl _⟩

theorem rk_acc (a : V.{u}) : Acc rk_lt a := by
  suffices ∀ b, b ≼ a → Acc rk_lt b from this a (rk_refl a)
  induction a with
  | sup _ f ih =>
    intro b hb
    refine ⟨b, fun c hc => ?_⟩
    obtain_dep ⟨i, hi⟩ := rk_lt_le hc hb
    exact ih i c hi

theorem rk_irrefl (a : V.{u}) : ¬ a ≺ a := by
  induction a using (show WellFounded rk_lt from ⟨rk_acc⟩).induction with
  | h a ih => exact fun k => ih a k k

theorem rk_not_le (em : EM) {a b : V.{u}} (h : ¬ a ≼ b) : b ≺ a := by
  induction a generalizing b with
  | sup _ f ih =>
    apply em_dn em
    intro hn
    apply h
    intro i
    apply em_dn em
    intro hi
    apply hn
    exact ⟨i, rk_le_iff.mpr fun j => ih i (fun k => hi ⟨j, k⟩)⟩

theorem rk_not_lt (em : EM) {a b : V.{u}} (h : ¬ a ≺ b) : b ≼ a :=
  em_dn em (fun hn => h (rk_not_le em hn))

theorem rk_child_le (a : V.{u}) : ∀ i, a.elem i ≼ a := by
  induction a with
  | sup _ f ih => exact fun i => rk_le_iff.mpr fun j => ⟨i, ih i j⟩

theorem rk_weaken {a b : V.{u}} (h : a ≺ b) : a ≼ b :=
  let ⟨i, hi⟩ := h; rk_trans hi (rk_child_le b i)

theorem rk_equiv (em : EM) {a b : V.{u}} (h : V.eq a b) : a ≼ b := by
  induction a generalizing b with
  | sup _ f ih =>
    cases b with
    | sup _ g =>
      intro i
      obtain_dep ⟨j, hj⟩ := em_dn em (h.1 i)
      exact ⟨j, ih i hj⟩

theorem rk_mem (em : EM) {x a : V.{u}} (h : x ∈ a) : x ≺ a := by
  obtain_dep ⟨i, hi⟩ := em_dn em h
  exact ⟨i, rk_equiv em hi⟩

/-- 任意有见证的性质都有秩最小的见证。这里只在命题内消去存在。 -/
noncomputable def rk_min (P : V.{u} → Prop) (a : V.{u}) := P a ∧ ∀ b, P b → a ≼ b

theorem rk_min_exists (em : EM) {P : V.{u} → Prop} (h : ∃ a, P a) : ∃ a, rk_min P a := by
  obtain_dep ⟨a, ha⟩ := h
  induction a using (show WellFounded rk_lt from ⟨rk_acc⟩).induction with
  | h a ih =>
    rcases em (∃ b, b ≺ a ∧ P b) with ⟨b, hb, hp⟩ | hn
    · exact ih b hb hp
    · exact ⟨a, ha, fun b hp => rk_not_lt em fun hb => hn ⟨b, hb, hp⟩⟩

/-- 每个分支取前一层的幂集，再合并。叶节点给出空层。 -/
noncomputable def rk_level : V.{u} → V.{u}
  | .sup ι f => V.union (.sup ι fun i => V.power (rk_level (f i)))

theorem rk_level_mem (em : EM) (a x : V.{u}) : x ∈ rk_level a ↔ x ≺ a := by
  induction a generalizing x with
  | sup ι f ih =>
    let s := V.sup ι (fun i => V.power (rk_level (f i)))
    constructor
    · intro hx
      obtain_dep ⟨z, hz, h⟩ := em_dn em ((V.union_mem s x).mp hx)
      obtain_dep ⟨i, e⟩ := em_dn em hz
      have hs := (V.power_mem _ _).mp ((V.mem_right e).mp h)
      exact ⟨i, rk_le_iff.mpr fun j => (ih i _).mp (hs _ (V.elem_mem x j))⟩
    · rintro ⟨i, hi⟩
      apply (V.union_mem s x).mpr
      refine nn_in ⟨s.elem i, V.elem_mem s i, (V.power_mem _ _).mpr ?_⟩
      intro y hy
      exact (ih i y).mpr (rk_lt_le (rk_mem em hy) hi)

theorem rk_level_le (em : EM) (a : V.{u}) : rk_level a ≼ a :=
  rk_le_iff.mpr fun i => (rk_level_mem em a _).mp (V.elem_mem _ i)

end YesMetaZFC.Model.RankModel
end _merged_0_Rank

section _merged_1_Semantics
/-! # 纯隶属公式在树类中的解释

对象等号沿用树模型的双模拟，量词在同一个类中取值。查询保存原始有类型
的公式及其全部参数；在不同累积层中解释时只更换量词域。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory
universe u v
attribute [local implicit_reducible] SetTheory.signature

noncomputable abbrev rk_alg (D : V.{u} → Prop) : Sem_algebra.{0,0,0, u+1, u+1} ℒ :=
  { Zermelo.algebra with
    disj := fun p q ρ => p ρ ∨ q ρ
    all := fun _ p ρ => ∀ x, D x → p (ρ.pushBound x)
    ex := fun _ p ρ => ∃ x, D x ∧ p (ρ.pushBound x) }

noncomputable abbrev rk_sat (D : V.{u} → Prop) {b f} (φ : FirstOrder.Formula ℒ b f)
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
noncomputable def map {α : Type u} {β : Type v} (q : Query α) (f : α → β) : Query β :=
  ⟨q.ctx, q.body, fun i => f (q.param i)⟩

noncomputable def holds (q : Query V.{u}) (D : V.{u} → Prop) (x : V.{u}) : Prop :=
  rk_sat D q.body ((⟨q.param, FirstOrder.Assignment.empty⟩ : Zermelo.Env q.ctx []).pushBound x)

noncomputable def bounded (q : Query V.{u}) (a : V.{u}) := ∀ {s} (i : Variable q.ctx s), q.param i ≼ a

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
    obtain_dep ⟨j, hj⟩ := h .here
    obtain_dep ⟨f, hf⟩ := ih (fun i => p (.there i)) (fun i => h (.there i))
    exact ⟨(fun i => match i with | .here => j | .there i => f i),
      fun i => match i with | .here => hj | .there i => hf i⟩

theorem bounded_rep (em : EM) {q : Query V.{u}} {g : V.{u}} (h : q.bounded g) :
    ∃ k : Query (rk_level (V.succ g)).idx, ∀ D y,
      q.holds D y ↔ (k.map (rk_level (V.succ g)).elem).holds D y := by
  let a := rk_level (V.succ g)
  have hp {s} (i : Variable q.ctx s) : q.param i ∈ a :=
    (rk_level_mem em _ _).mpr ⟨.inr ⟨⟩, h i⟩
  obtain_dep ⟨f, hf⟩ := tuple_rep q.param (fun i => em_dn em (hp i))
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
    obtain_dep ⟨g, hg, hag, hp⟩ := ih (fun i => p (.there i)) (fun i => h (.there i))
    rcases em (p .here ≼ g) with he | hn
    · exact ⟨g, hg, hag, fun i => match i with | .here => he | .there j => hp j⟩
    · have he := rk_weaken (rk_not_le em hn)
      exact ⟨p .here, h .here, rk_trans hag he,
        fun i => match i with | .here => rk_refl _ | .there j => rk_trans (hp j) he⟩

end Query
end YesMetaZFC.Model.RankModel
end _merged_1_Semantics
