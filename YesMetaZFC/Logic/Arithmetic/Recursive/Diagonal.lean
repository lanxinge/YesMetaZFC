import YesMetaZFC.Logic.Arithmetic.Recursive.Universal
import YesMetaZFC.Logic.Arithmetic.Recursive.Sets

/-! # 递归集合的对角限制

坐标 e 编码一对正反验证器。每个阶段同时检查一个证书和一个燃料值；
首次接受永久确定该坐标，双方同时接受时取正方。即使程序对无效，
每个坐标也只施加一个相容的方向要求。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Diagonal
open NatPairing PrimitiveRecursive
set_option autoImplicit false

def observe_l (p e s : Nat) : Nat := Universal.sim_l (snd_l s) p (pair_l e (fst_l s))

def event_l (e s : Nat) : Nat :=
  if observe_l (fst_l e) e s = 2 then 1 else if observe_l (snd_l e) e s = 2 then 2 else 0

def verdict_l (e : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if verdict_l e n = 0 then event_l e n else verdict_l e n

private theorem observe_rec_m {p e s : Nat → Nat} (hp : Rec_d p) (he : Rec_d e) (hs : Rec_d s) :
    Rec_d (fun x => observe_l (p x) (e x) (s x)) :=
  Universal.sim_rec_m hs.snd_m hp (he.pair_m hs.fst_m)

private theorem event_rec_m {e s : Nat → Nat} (he : Rec_d e) (hs : Rec_d s) :
    Rec_d (fun x => event_l (e x) (s x)) :=
  Rec_d.if_eq_m (observe_rec_m he.fst_m he hs) (.const_m 2) (.const_m 1)
    (Rec_d.if_eq_m (observe_rec_m he.snd_m he hs) (.const_m 2) (.const_m 2) (.const_m 0))

theorem verdict_rec_m {e d : Nat → Nat} (he : Rec_d e) (hd : Rec_d d) :
    Rec_d (fun x => verdict_l (e x) (d x)) := by
  let g (z : Nat) := if snd_l (snd_l z) = 0 then event_l (fst_l z) (fst_l (snd_l z)) else snd_l (snd_l z)
  have r : Rec_d (fun z => snd_l (snd_l z)) := .snd_m (.snd_m .id_m)
  have hg : Rec_d g := Rec_d.if_eq_m r (.const_m 0)
    (event_rec_m (.fst_m .id_m) (.fst_m (.snd_m .id_m))) r
  have eq (a n : Nat) : run_l (fun _ => 0) g a n = verdict_l a n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [run_l, g, fst_pair_l, snd_pair_l, ih, verdict_l]
  simpa only [eq] using Rec_d.run_m (.const_m 0) hg he hd

theorem persist_m {e i j : Nat} (hi : verdict_l e i ≠ 0) (h : i ≤ j) :
    verdict_l e j = verdict_l e i := by
  induction h with
  | refl => rfl
  | step _ ih => simp [verdict_l, ih, hi]

private theorem accepts_m (c : code_m) (e : Nat) :
    (∃ s, observe_l (Universal.index_l c) e s = 2) ↔ ∃ t, eval_l c (pair_l e t) = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    change Universal.sim_l _ _ _ = 2 at hs
    have h := Universal.sound_m (snd_l s) c (pair_l e (fst_l s)) (by omega)
    exact ⟨fst_l s, by omega⟩
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk⟩ := Universal.complete_m c (pair_l e t)
    exact ⟨pair_l t k, by simp only [observe_l, fst_pair_l, snd_pair_l, hk k (Nat.le_refl _), ht]⟩

private theorem forced_m {e s v : Nat} (h : event_l e s = v) (ok : ∀ i, event_l e i = 0 ∨ event_l e i = v) :
    verdict_l e (s+1) = v := by
  have all (n : Nat) : verdict_l e n = 0 ∨ verdict_l e n = v := by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      by_cases z : verdict_l e n = 0
      · simpa only [verdict_l, ite_eq_left z] using ok n
      · simpa only [verdict_l, ite_eq_right z] using ih
  rcases all s with z | z <;> simp [verdict_l, z, h]

/-- 每个递归集合都有一个坐标，树在这个坐标强制与该集合相反的方向。 -/
theorem diagonal_m {P : Nat → Prop} (hp : RecSet_d P) :
    ∃ e d, (P e ∧ verdict_l e d = 1) ∨ (¬ P e ∧ verdict_l e d = 2) := by
  obtain ⟨⟨p, h₀, ep⟩, q, h₁, eq⟩ := hp
  obtain ⟨u, rfl⟩ := PrimitiveRecursive.complete_m h₀
  obtain ⟨v, rfl⟩ := PrimitiveRecursive.complete_m h₁
  let e := pair_l (Universal.index_l u) (Universal.index_l v)
  have pos : P e ↔ ∃ s, observe_l (fst_l e) e s = 2 := by
    simpa only [e, fst_pair_l] using (ep e).trans (accepts_m u e).symm
  have neg : (¬ P e) ↔ ∃ s, observe_l (snd_l e) e s = 2 := by
    simpa only [e, snd_pair_l] using (eq e).trans (accepts_m v e).symm
  by_cases h : P e
  · obtain ⟨s, hs⟩ := pos.mp h
    have no (i : Nat) : observe_l (snd_l e) e i ≠ 2 := fun k => neg.mpr ⟨i, k⟩ h
    refine ⟨e, s+1, Or.inl ⟨h, forced_m (by simp [event_l, hs]) ?_⟩⟩
    intro i
    by_cases k : observe_l (fst_l e) e i = 2 <;> simp [event_l, k, no]
  · obtain ⟨s, hs⟩ := neg.mp h
    have no (i : Nat) : observe_l (fst_l e) e i ≠ 2 := fun k => h (pos.mpr ⟨i, k⟩)
    refine ⟨e, s+1, Or.inr ⟨h, forced_m (by simp [event_l, hs, no]) ?_⟩⟩
    intro i
    by_cases k : observe_l (snd_l e) e i = 2 <;> simp [event_l, k, no]

/-- 两个可枚举的方向要求。true 表示要求右行。 -/
def side_d (b : Bool) (e : Nat) : Prop := ∃ d, verdict_l e d = if b then 2 else 1

theorem side_ce_m (b : Bool) : Ce_d (side_d b) := by
  have h := (verdict_rec_m (Rec_d.prim_m .left) (Rec_d.prim_m .right)).graph_m
    primitive_l.id_m (primitive_l.const_m (if b then 2 else 1))
  exact h.ex_m.congr_m (fun _ => by simp only [fst_pair_l, snd_pair_l, side_d])

theorem sides_disjoint_m {e : Nat} (h : side_d true e) : ¬ side_d false e := by
  rintro ⟨k, hk⟩
  obtain ⟨j, hj⟩ := h
  change verdict_l e k = 1 at hk
  change verdict_l e j = 2 at hj
  rcases Nat.le_total j k with le | le
  · have eq := persist_m (show verdict_l e j ≠ 0 by omega) le; omega
  · have eq := persist_m (show verdict_l e k ≠ 0 by omega) le; omega

theorem no_separator_m {P : Nat → Prop} (hp : RecSet_d P)
    (yes : ∀ e, side_d true e → P e) (no : ∀ e, side_d false e → ¬ P e) : False := by
  obtain ⟨e, k, ⟨p, h⟩ | ⟨p, h⟩⟩ := diagonal_m hp
  · exact no e ⟨k, h⟩ p
  · exact p (yes e ⟨k, h⟩)

end YesMetaZFC.Logic.Arithmetic.Recursive.Diagonal
