import YesMetaZFC.Model.ZF.Semantics

/-! # 一阶可定义见证的共尾性

在高度 r 处，一条带参查询贡献其见证的最小秩。高度 b 若连同有限序数和
参数秩至多为 b 的全部查询共尾于 r，就称它能到达 r。取所有这样的查询，
使整个定义既不需要选共尾映射，也不需要把公式或参数编码成模型内的集合。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

def rk_scan (r : V.{u}) (q : Query V.{u}) : V.{u} → Prop :=
  rk_min fun y => y ≺ r ∧ q.holds (· ≺ r) y

def rk_reach (r b : V.{u}) : Prop := ∀ t, t ≺ r →
  t ≼ b ∨ (∃ n, V.nat n ≺ r ∧ t ≼ V.nat n) ∨
    ∃ (q : Query V.{u}) (y : V.{u}), q.bounded b ∧ rk_scan r q y ∧ t ≼ y

def rk_good (r : V.{u}) : Prop :=
  (∃ t, t ≺ r) → ∃ b, b ≺ r ∧ rk_reach r b

/-- 所有不高于 x 的秩都能到达时，把 x 纳入模型。 -/
def rk_domain (x : V.{u}) : Prop := ∀ r, r ≼ x → rk_good r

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
  obtain ⟨b, hb, hr⟩ := p ⟨t, rk_lt_le ht k⟩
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
