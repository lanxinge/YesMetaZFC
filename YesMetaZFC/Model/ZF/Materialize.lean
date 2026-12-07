import YesMetaZFC.Model.ZF.Semantics

section _merged_0_Reach
/-! # 一阶可定义见证的共尾性

在高度 r 处，一条带参查询贡献其见证的最小秩。高度 b 若连同有限序数和
参数秩至多为 b 的全部查询共尾于 r，就称它能到达 r。取所有这样的查询，
使整个定义既不需要选共尾映射，也不需要把公式或参数编码成模型内的集合。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

noncomputable def rk_scan (r : V.{u}) (q : Query V.{u}) : V.{u} → Prop :=
  rk_min fun y => y ≺ r ∧ q.holds (· ≺ r) y

noncomputable def rk_reach (r b : V.{u}) : Prop := ∀ t, t ≺ r →
  t ≼ b ∨ (∃ n, V.nat n ≺ r ∧ t ≼ V.nat n) ∨
    ∃ (q : Query V.{u}) (y : V.{u}), q.bounded b ∧ rk_scan r q y ∧ t ≼ y

noncomputable def rk_good (r : V.{u}) : Prop :=
  (∃ t, t ≺ r) → ∃ b, b ≺ r ∧ rk_reach r b

/-- 所有不高于 x 的秩都能到达时，把 x 纳入模型。 -/
noncomputable def rk_domain (x : V.{u}) : Prop := ∀ r, r ≼ x → rk_good r

theorem rk_domain_mem (em : EM) {a x : V.{u}} (ha : rk_domain a) (hx : x ∈ a) : rk_domain x :=
  fun r h => ha r (rk_trans h (rk_weaken (rk_mem em hx)))

theorem rk_cut {r s : V.{u}} (h : r ≼ s) (k : s ≼ r) (x : V.{u}) : x ≺ r ↔ x ≺ s :=
  ⟨fun e => rk_lt_le e h, fun e => rk_lt_le e k⟩

theorem rk_min_congr {P Q : V.{u} → Prop} (h : ∀ x, P x ↔ Q x) (a : V.{u}) :
    rk_min P a ↔ rk_min Q a :=
  ⟨fun ⟨p, hp⟩ => ⟨(h a).mp p, fun b hb => hp b ((h b).mpr hb)⟩,
   fun ⟨q, hq⟩ => ⟨(h a).mpr q, fun b hb => hq b ((h b).mp hb)⟩⟩

theorem rk_scan_congr {r s : V.{u}} (h : r ≼ s) (k : s ≼ r) (q : Query V.{u}) (y : V.{u}) :
    rk_scan r q y ↔ rk_scan s q y :=
  rk_min_congr (fun x => and_congr (rk_cut h k x) (q.holds_congr (rk_cut h k) (V.eq_refl x))) y

theorem rk_reach_mono {r s a b : V.{u}} (h : r ≼ s) (k : s ≼ r) (e : a ≼ b)
    (p : rk_reach r a) : rk_reach s b := by
  intro t ht
  rcases p t (rk_lt_le ht k) with v | ⟨n, hn, hv⟩ | ⟨q, y, hq, hy, hv⟩
  · exact .inl (rk_trans v e)
  · exact .inr (.inl ⟨n, rk_lt_le hn h, hv⟩)
  · exact .inr (.inr ⟨q, y, fun i => rk_trans (hq i) e, (rk_scan_congr h k q y).mp hy, hv⟩)

theorem rk_good_congr {r s : V.{u}} (h : r ≼ s) (k : s ≼ r) (p : rk_good r) : rk_good s := by
  rintro ⟨t, ht⟩
  obtain_dep ⟨b, hb, hr⟩ := p ⟨t, rk_lt_le ht k⟩
  exact ⟨b, rk_lt_le hb h, rk_reach_mono h k (rk_refl _) hr⟩

theorem rk_domain_empty : rk_domain V.empty.{u} := by
  rintro r hr ⟨t, ht⟩
  obtain ⟨i, _⟩ := rk_lt_le ht hr
  exact i.elim

private theorem below_succ {x a : V.{u}} (h : x ≺ V.succ a) : x ≼ a := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | inl j => exact rk_trans hi (rk_child_le a j)
  | inr _ => exact hi

theorem rk_domain_succ (em : EM) {a : V.{u}} (ha : rk_domain a) : rk_domain (V.succ a) := by
  intro r hr
  rcases em (V.succ a ≼ r) with hs | hn
  · apply rk_good_congr hs hr
    exact fun _ => ⟨a, ⟨.inr ⟨⟩, rk_refl _⟩, fun _ ht => .inl (below_succ ht)⟩
  · exact ha r (below_succ (rk_not_le em hn))

/-- 量词域含有实际的 ω 树及其每个有限序数。 -/
theorem rk_domain_omega (em : EM) : rk_domain V.omega.{u} := by
  have finite (n : Nat) : rk_domain (V.nat.{u} n) := by
    induction n with | zero => exact rk_domain_empty | succ n ih => exact rk_domain_succ em ih
  intro r hr
  rcases em (V.omega ≼ r) with hs | hn
  · apply rk_good_congr hs hr
    refine fun _ => ⟨V.empty, ⟨⟨0⟩, rk_refl _⟩,?_⟩
    rintro t ⟨i, hi⟩
    exact .inr (.inl ⟨i.down, rk_child V.omega i, hi⟩)
  · obtain ⟨i, hi⟩ := rk_not_le em hn
    exact finite i.down r hi

/-- 第一个不可达高度以下恰为模型的量词域。 -/
theorem rk_domain_cut (em : EM) {r : V.{u}} (h : rk_min (fun a => ¬ rk_good a) r) (x : V.{u}) :
    rk_domain x ↔ x ≺ r := by
  constructor
  · intro hx
    exact rk_not_le em fun hr => h.1 (hx r hr)
  · intro hx s hs
    exact em_dn em fun hn => rk_irrefl r (rk_le_lt (h.2 s hn) (rk_le_lt hs hx))

/-- 若 r 不可达，则任意固定参数界都给出一个统一的见证秩界。 -/
theorem rk_cut_bound (em : EM) {r b : V.{u}} (hr : ¬ rk_reach r b) :
    ∃ t, t ≺ r ∧ ∀ (q : Query V.{u}) y, q.bounded b → rk_scan r q y → y ≺ t := by
  apply em_dn em
  intro hn
  apply hr
  intro t ht
  apply Or.inr ∘ Or.inr
  apply em_dn em
  intro hn'
  exact hn ⟨t, ht, fun q y hq hy => rk_not_le em fun he => hn' ⟨q, y, hq, hy, he⟩⟩

end YesMetaZFC.Model.RankModel
end _merged_0_Reach

section _merged_1_Materialize
/-! # 由可访问性得到秩的共同上界

沿用 Carneiro 在 ConZF 中的两步递归，先求参数界 g，再枚举 V_(g+1) 中的有限参数。
递归状态直接取描述目标秩的谓词。收集只需要支配目标，因此递归返回上界，
每个输入的最小见证秩只以谓词给出。参见 [ConZF](https://github.com/digama0/ConZF)。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

private noncomputable abbrev Spec := V.{u} → Prop
private noncomputable def unique_rank (P : Spec.{u}) := ∀ {a b}, P a → P b → a ≼ b

private noncomputable def low (P : Spec.{u}) (b : V.{u}) : Prop :=
  ∃ r, P r ∧ rk_min (fun z => z ≺ r ∧ rk_reach r z) b

private noncomputable def output (P : Spec.{u}) (q : Query V.{u}) (y : V.{u}) : Prop :=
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
private noncomputable def guard (p : Prop) (f : p → V.{u}) : V.{u} :=
  .sup ((h : PLift p) × (f h.down).idx) fun j => (f j.1.down).elem j.2

private theorem guard_le {p : Prop} {f : p → V.{u}} (h : p) : f h ≼ guard p f :=
  rk_le_iff.mpr fun i => ⟨⟨⟨h⟩, i⟩, rk_refl _⟩

private noncomputable def param_bound (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) : V.{u} :=
  guard (∃ b, low P b) fun h => rec (low P) (.low h)

private noncomputable def branch (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) (q : Query V.{u}) : V.{u} :=
  guard (∃ y, output P q y) fun h => rec (output P q) (.query q h)

private noncomputable def step (P : Spec.{u}) (rec : ∀ B, Child B P → V.{u}) : V.{u} :=
  let g := param_bound P rec
  let a := rk_level (V.succ g)
  .sup (Option (ULift.{u} Nat ⊕ Query a.idx)) fun
    | none => g
    | some (.inl n) => V.nat n.down
    | some (.inr k) => branch P rec (k.map a.elem)

private noncomputable def bound (P : Spec.{u}) (h : Acc Child P) : V.{u} :=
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
end _merged_1_Materialize
