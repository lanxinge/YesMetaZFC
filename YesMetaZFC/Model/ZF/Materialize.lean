import YesMetaZFC.Model.ZF.Reach

/-! # 由可访问性得到秩的共同上界

沿用 Carneiro 在 ConZF 中的两步递归，先求参数界 g，再枚举 V_(g+1) 中的有限参数。
递归状态直接取描述目标秩的谓词。收集只需要支配目标，因此递归返回上界，
每个输入的最小见证秩只以谓词给出。参见 [ConZF](https://github.com/digama0/ConZF)。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

private abbrev Spec := V.{u} → Prop
private def unique_rank (P : Spec.{u}) := ∀ {a b}, P a → P b → a ≼ b

private def low (P : Spec.{u}) (b : V.{u}) : Prop :=
  ∃ r, P r ∧ rk_min (fun z => z ≺ r ∧ rk_reach r z) b

private def output (P : Spec.{u}) (q : Query V.{u}) (y : V.{u}) : Prop :=
  ∃ r, P r ∧ rk_scan r q y

private inductive Child : Spec.{u} → Spec.{u} → Prop where
  | low {P} : (∃ b, low P b) → Child (low P) P
  | query {P} (q : Query V.{u}) : (∃ y, output P q y) → Child (output P q) P

private theorem child_order {P B : Spec.{u}} (s : unique_rank P) (h : Child B P) :
    unique_rank B ∧ ∀ {r y}, P r → B y → y ≺ r := by
  cases h with
  | low _ =>
    constructor
    · rintro b c ⟨r, hr, hb⟩ ⟨t, ht, hc⟩
      exact hb.2 c ⟨rk_lt_le hc.1.1 (s ht hr),
        rk_reach_mono (s ht hr) (s hr ht) (rk_refl c) hc.1.2⟩
    · rintro r y hr ⟨t, ht, hy⟩
      exact rk_lt_le hy.1.1 (s ht hr)
  | query q _ =>
    constructor
    · rintro b c ⟨r, hr, hb⟩ ⟨t, ht, hc⟩
      exact hb.2 c ((rk_scan_congr (s ht hr) (s hr ht) q c).mp hc).1
    · rintro r y hr ⟨t, ht, hy⟩
      exact rk_lt_le hy.1.1 (s ht hr)

private theorem child_nonempty {P B : Spec.{u}} (h : Child B P) : ∃ y, B y := by
  cases h with | low h | query _ h => exact h

/-- 把依赖于命题证明的一棵树并入结果。命题为空时得到空树。 -/
private def guard (p : Prop) (f : p → V.{u}) : V.{u} :=
  .sup ((h : PLift p) × (f h.down).idx) fun j => (f j.1.down).elem j.2

private theorem guard_le {p : Prop} {f : p → V.{u}} (h : p) : f h ≼ guard p f :=
  rk_le_iff.mpr fun i => ⟨⟨⟨h⟩, i⟩, rk_refl _⟩

private def param_bound (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) : V.{u} :=
  guard (∃ b, low P b) fun h => rec (low P) (.low h)

private def branch (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) (q : Query V.{u}) : V.{u} :=
  guard (∃ y, output P q y) fun h => rec (output P q) (.query q h)

private def step (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) : V.{u} :=
  let g := param_bound P rec
  let a := rk_level (V.succ g)
  .sup (Option (ULift.{u} Nat ⊕ Query a.idx)) fun
    | none => g
    | some (.inl n) => V.nat n.down
    | some (.inr k) => branch P rec (k.map a.elem)

private def bound (P : Spec.{u}) (h : Acc Child P) : V.{u} :=
  Acc.rec (motive := fun _ _ => V.{u}) (fun P _ rec => step P rec) h

private theorem bound_eq (P : Spec.{u}) (h : Acc Child P) :
    bound P h = step P (fun _ e => bound _ (h.inv e)) := by cases h; rfl

private theorem step_le (em : EM) {P : Spec.{u}} {r : V.{u}} (hr : P r) (hg : rk_good r)
    (rec : ∀ B, Child B P → V.{u}) (ih : ∀ B (h : Child B P) y, B y → y ≼ rec B h) :
    r ≼ step P rec := by
  apply rk_le_iff.mpr
  intro i
  let t := r.elem i
  have ht := rk_child r i
  obtain ⟨b, hb⟩ := rk_min_exists em (hg ⟨t, ht⟩)
  have hl : low P b := ⟨r, hr, hb⟩
  let g := param_bound P rec
  have hbg : b ≼ g := rk_trans (ih _ (.low ⟨b, hl⟩) b hl) (guard_le (f := fun h => rec _ (.low h)) ⟨b, hl⟩)
  rcases hb.1.2 t ht with h | ⟨n, _, h⟩ | ⟨q, y, hq, hy, h⟩
  · exact ⟨none, rk_trans h hbg⟩
  · exact ⟨some (.inl ⟨n⟩), h⟩
  · let a := rk_level (V.succ g)
    obtain ⟨k, hk⟩ := Query.bounded_rep em (q := q) (g := g) (fun j => rk_trans (hq j) hbg)
    let q' := k.map a.elem
    have hy' : output P q' y := ⟨r, hr,
      (rk_min_congr (fun z => and_congr Iff.rfl (hk (· ≺ r) z)) y).mp hy⟩
    exact ⟨some (.inr k), rk_trans h (rk_trans (ih _ (.query q' ⟨y, hy'⟩) y hy')
      (guard_le (f := fun h => rec _ (.query q' h)) ⟨y, hy'⟩))⟩

/-- 先在 Prop 中证明描述树可访问，再以 Acc 的大消去计算上界。 -/
private theorem realize (em : EM) {r : V.{u}} {P : Spec.{u}}
    (s : unique_rank P) (hr : P r) (hd : rk_domain r) : Acc Child P ∧ ∀ h, r ≼ bound P h := by
  induction r using (show WellFounded rk_lt from ⟨rk_acc⟩).induction generalizing P with
  | h r ih =>
    have sub (B : Spec.{u}) (e : Child B P) (y : V.{u}) (hy : B y) :=
      let hy' := (child_order s e).2 hr hy
      ih y hy' (child_order s e).1 hy (fun z hz => hd z (rk_trans hz (rk_weaken hy')))
    constructor
    · refine ⟨P, fun B e => ?_⟩
      obtain ⟨y, hy⟩ := child_nonempty e
      exact (sub B e y hy).1
    · intro h
      rw [bound_eq]
      exact step_le em hr (hd r (rk_refl r)) _ (fun B e y hy => (sub B e y hy).2 _)

/-- 小指标族只要逐点在域内有见证，其最小见证秩在外部就有共同上界。 -/
theorem rk_family_bound (em : EM) {ι : Type u} (P : ι → V.{u} → Prop)
    (h : ∀ i, ∃ y, rk_domain y ∧ P i y) :
    ∃ b : V.{u}, ∀ i, ∃ y, P i y ∧ y ≺ b := by
  let A i := rk_min fun y => rk_domain y ∧ P i y
  have ex i : ∃ y, A i y := rk_min_exists em (h i)
  have s i : unique_rank (A i) := fun hy hz => hy.2 _ hz.1
  have acc i : Acc Child (A i) := (ex i).elim fun _ hy => (realize em (s i) hy hy.1.1).1
  refine ⟨.sup ι (fun i => bound (A i) (acc i)), fun i => ?_⟩
  obtain ⟨y, hy⟩ := ex i
  exact ⟨y, hy.1.2, i, (realize em (s i) hy hy.1.1).2 _⟩

end YesMetaZFC.Model.RankModel
