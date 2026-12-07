import YesMetaZFC.Logic.Arithmetic.Recursive.Universal
import YesMetaZFC.Logic.Arithmetic.Recursive.Sets
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Logic.Arithmetic.BinaryWord

section _merged_0_Diagonal
/-! # 递归集合的对角限制

坐标 e 编码一对正反验证器。每个阶段同时检查一个证书和一个燃料值；
首次接受永久确定该坐标，双方同时接受时取正方。即使程序对无效，
每个坐标也只施加一个相容的方向要求。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Diagonal
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def observe_l (p e s : Nat) : Nat := Universal.sim_l (snd_l s) p (pair_l e (fst_l s))

noncomputable def event_l (e s : Nat) : Nat :=
  if observe_l (fst_l e) e s = 2 then 1 else if observe_l (snd_l e) e s = 2 then 2 else 0

noncomputable def verdict_l (e : Nat) : Nat → Nat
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
    obtain_dep ⟨k, hk⟩ := Universal.complete_m c (pair_l e t)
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
  obtain_dep ⟨⟨p, h₀, ep⟩, q, h₁, eq⟩ := hp
  obtain ⟨u, rfl⟩ := PrimitiveRecursive.complete_m h₀
  obtain ⟨v, rfl⟩ := PrimitiveRecursive.complete_m h₁
  let e := pair_l (Universal.index_l u) (Universal.index_l v)
  have pos : P e ↔ ∃ s, observe_l (fst_l e) e s = 2 := by
    simpa only [e, fst_pair_l] using (ep e).trans (accepts_m u e).symm
  have neg : (¬ P e) ↔ ∃ s, observe_l (snd_l e) e s = 2 := by
    simpa only [e, snd_pair_l] using (eq e).trans (accepts_m v e).symm
  by_cases h : P e
  · obtain_dep ⟨s, hs⟩ := pos.mp h
    have no (i : Nat) : observe_l (snd_l e) e i ≠ 2 := fun k => neg.mpr ⟨i, k⟩ h
    refine ⟨e, s+1, Or.inl ⟨h, forced_m (by simp [event_l, hs]) ?_⟩⟩
    intro i
    by_cases k : observe_l (fst_l e) e i = 2 <;> simp [event_l, k, no]
  · obtain_dep ⟨s, hs⟩ := neg.mp h
    have no (i : Nat) : observe_l (fst_l e) e i ≠ 2 := fun k => h (pos.mpr ⟨i, k⟩)
    refine ⟨e, s+1, Or.inr ⟨h, forced_m (by simp [event_l, hs, no]) ?_⟩⟩
    intro i
    by_cases k : observe_l (snd_l e) e i = 2 <;> simp [event_l, k, no]

/-- 两个可枚举的方向要求。true 表示要求右行。 -/
noncomputable def side_d (b : Bool) (e : Nat) : Prop := ∃ d, verdict_l e d = if b then 2 else 1

theorem side_ce_m (b : Bool) : Ce_d (side_d b) := by
  have h := (verdict_rec_m (Rec_d.prim_m .left) (Rec_d.prim_m .right)).graph_m
    primitive_l.id_m (primitive_l.const_m (if b then 2 else 1))
  exact h.ex_m.congr_m (fun _ => by simp only [fst_pair_l, snd_pair_l, side_d])

theorem sides_disjoint_m {e : Nat} (h : side_d true e) : ¬ side_d false e := by
  rintro ⟨k, hk⟩
  obtain_dep ⟨j, hj⟩ := h
  change verdict_l e k = 1 at hk
  change verdict_l e j = 2 at hj
  rcases Nat.le_total j k with le | le
  · have eq := persist_m (show verdict_l e j ≠ 0 by omega) le; omega
  · have eq := persist_m (show verdict_l e k ≠ 0 by omega) le; omega

theorem no_separator_m {P : Nat → Prop} (hp : RecSet_d P)
    (yes : ∀ e, side_d true e → P e) (no : ∀ e, side_d false e → ¬ P e) : False := by
  obtain_dep ⟨e, k, ⟨p, h⟩ | ⟨p, h⟩⟩ := diagonal_m hp
  · exact no e ⟨k, h⟩ p
  · exact p (yes e ⟨k, h⟩)

end YesMetaZFC.Logic.Arithmetic.Recursive.Diagonal
end _merged_0_Diagonal

section _merged_1_KleeneTree
/-! # 一棵没有递归路径的无限递归二叉树

长度 d 的词按堆顺序编码。只执行前 d 个对角阶段，已经确定的方向对所有
后继层继续有效。每个有限高度都用该阶段已经得到的判决显式补成一条路径。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.KleeneTree
open NatPairing PrimitiveRecursive Diagonal BinaryWord
set_option autoImplicit false

private noncomputable def gate_l (z : Nat) : Nat :=
  let a := fst_l z
  let i := snd_l z
  let v := verdict_l i a.log2
  let b := (a.testBit (a.log2-(i+1))).toNat
  if v=1 then (if b=0 then 1 else 0) else if v=2 then (if b=1 then 1 else 0) else 1

private theorem gate_rec_m : Rec_d gate_l := by
  have a : Rec_d fst_l := .prim_m .left
  have i : Rec_d snd_l := .prim_m .right
  have d := Rec_d.log2_m.comp_m a
  have k := d.sub_m (i.add_m (.const_m 1))
  have b := (Rec_d.prim_m (primitive_l.bit_m .left .right)).comp_m (a.pair_m k)
  simp only [fst_pair_l, snd_pair_l] at b
  have v := verdict_rec_m i d
  exact v.if_eq_m (.const_m 1) (b.eq_m (.const_m 0))
    (v.if_eq_m (.const_m 2) (b.eq_m (.const_m 1)) (.const_m 1))

noncomputable def tree_d (a : Nat) : Prop := a ≠ 0 ∧ all_l gate_l a a.log2 = 1

theorem tree_rec_m : RecSet_d tree_d :=
  (RecSet_d.eq_m primitive_l.id_m (primitive_l.const_m 0)).not_m.and_m
    (RecSet_d.of_rec_m (gate_rec_m.all_m Rec_d.id_m Rec_d.log2_m))

private theorem gate_iff_m (a i : Nat) : gate_l (pair_l a i) = 1 ↔
    (verdict_l i a.log2 = 1 → a.testBit (a.log2-(i+1)) = false) ∧
    (verdict_l i a.log2 = 2 → a.testBit (a.log2-(i+1)) = true) := by
  by_cases h : verdict_l i a.log2 = 1 <;> by_cases k : verdict_l i a.log2 = 2 <;>
    cases b : a.testBit (a.log2-(i+1)) <;> simp_all [gate_l]

theorem word_mem_m (f : Nat → Bool) (n : Nat) : tree_d (word_l f n) ↔
    ∀ i < n, (verdict_l i n = 1 → f i = false) ∧ (verdict_l i n = 2 → f i = true) := by
  rw [tree_d, and_iff_right (word_ne_zero_m f n), word_height_m, all_iff_l]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [gate_iff_m, word_height_m, word_bit_m f hi]

theorem prefix_m {f : Nat → Bool} {k n : Nat} (hk : k ≤ n) (h : tree_d (word_l f n)) :
    tree_d (word_l f k) := by
  apply (word_mem_m f k).mpr
  intro i hi
  have ok := (word_mem_m f n).mp h i (Nat.lt_of_lt_of_le hi hk)
  exact ⟨fun v => ok.1 ((persist_m (by omega) hk).trans v),
    fun v => ok.2 ((persist_m (by omega) hk).trans v)⟩

theorem levels_m (n : Nat) : ∃ f : Nat → Bool, ∀ k ≤ n, tree_d (word_l f k) := by
  refine ⟨fun i => decide (verdict_l i n = 2), fun k hk => (word_mem_m _ k).mpr ?_⟩
  intro i _
  constructor <;> intro h
  all_goals simp [persist_m (i := k) (e := i) (by omega) hk, h]

/-- 无限路径恰好分离两个可枚举方向集。 -/
theorem path_iff_separator_m (f : Nat → Bool) :
    (∀ n, tree_d (word_l f n)) ↔
    (∀ i, side_d true i → f i = true) ∧ (∀ i, side_d false i → f i = false) := by
  constructor
  · intro path
    have force (i d : Nat) :
        (verdict_l i d = 1 → f i = false) ∧ (verdict_l i d = 2 → f i = true) := by
      let n := max d (i+1)
      have b := (word_mem_m f n).mp (path n) i (Nat.le_max_right _ _)
      have hd : d ≤ n := Nat.le_max_left _ _
      exact ⟨fun h => b.1 ((persist_m (by omega) hd).trans h),
        fun h => b.2 ((persist_m (by omega) hd).trans h)⟩
    exact ⟨fun i ⟨d, h⟩ => (force i d).2 h, fun i ⟨d, h⟩ => (force i d).1 h⟩
  · rintro ⟨yes, no⟩ n
    exact (word_mem_m f n).mpr (fun i _ => ⟨fun h => no i ⟨n, h⟩, fun h => yes i ⟨n, h⟩⟩)

theorem no_rec_path_m {P : Nat → Prop} (hp : RecSet_d P) {f : Nat → Bool}
    (hf : ∀ i, P i ↔ f i = true) (path : ∀ n, tree_d (word_l f n)) : False := by
  obtain_dep ⟨yes, no⟩ := (path_iff_separator_m f).mp path
  exact no_separator_m hp (fun i h => (hf i).mpr (yes i h)) (fun i h p => by
    have eq := (hf i).mp p
    rw [no i h] at eq
    cases eq)

end YesMetaZFC.Logic.Arithmetic.Recursive.KleeneTree
end _merged_1_KleeneTree
