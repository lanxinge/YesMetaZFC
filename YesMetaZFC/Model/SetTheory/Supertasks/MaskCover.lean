import YesMetaZFC.Model.SetTheory.Supertasks.MaskCandidates
import YesMetaZFC.Model.SetTheory.Supertasks.WitnessBound

/-! # 固定测试族的代价与 EDfin 的星覆盖数

三角阵第 k 行有 k+1 点。集合用行谓词表示，行外的项一律忽略。
每一族的成员各有自己的统一宽度，不能让宽度随行变化。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Masks
open Urn Energy Classical
universe u

/-- 改动位数占整段长度的比例趋于零。 -/
defₛ Negligible_l (X Y : Mask) : Prop :=
  ∀ p : Nat, ∃ b, ∀ k, b ≤ k →
    p * tally_l (fun i => ¬ (X k i ↔ Y k i)) (size_l k) ≤ size_l k

defₛ Separates_l {I : Type u} (F : I → Mask) : Prop :=
  ∀ X Y, (∀ i, Same_l (F i) X Y) → Negligible_l X Y

defₛ Narrow_l (A : Mask) : Prop :=
  ∃ m, ∀ k, tally_l (A k) (k+1) ≤ m

defₛ Infinite_l (X : Mask) : Prop :=
  Often_l (fun k => ∃ j, j < k+1 ∧ X k j)

defₛ StarCover_l {I : Type u} (A : I → Mask) : Prop :=
  (∀ i, Narrow_l (A i)) ∧
    ∀ X, Infinite_l X → ∃ i, Infinite_l (fun k j => X k j ∧ A i k j)

variable {I : Type u} {X Y : Mask}

theoremₛ not_often_l {p} (h : ¬ Often_l p) : ∃ k, ∀ i, k ≤ i → ¬ p i := by
  apply Classical.byContradiction
  intro no
  exact h (fun i => Classical.byContradiction fun miss => no ⟨i,fun j l t => miss ⟨j,l,t⟩⟩)

theoremₛ tally_cover_l {P Q R : Bits} (h : ∀ i, P i → Q i ∨ R i) (n : Nat) :
    tally_l P n ≤ tally_l Q n + tally_l R n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hn := h n
    simp only [tally_l]
    by_cases p : P n <;> by_cases q : Q n <;> by_cases r : R n <;>
      simp only [p,q,r,ite_true,ite_false] <;> first | omega | exact ((hn p).elim q r).elim

theoremₛ Negligible_l.same_l (small : Negligible_l X Y) (T : Mask) : Same_l T X Y := by
  intro p
  obtain ⟨b,ok⟩ := small p
  refine ⟨b,fun k l n v => ?_⟩
  let D i := ¬ (X k i ↔ Y k i)
  have bd : p*tally_l D n ≤ size_l k :=
    Nat.le_trans (Nat.mul_le_mul_left p (tally_bound_l D v)) (ok k l)
  apply near_of_le_l bd
  · apply tally_cover_l
    rintro i ⟨a,t⟩
    by_cases y : Y k i
    · exact Or.inl ⟨a,y⟩
    · exact Or.inr (fun e => y (e.mp t))
  · apply tally_cover_l
    rintro i ⟨a,t⟩
    by_cases x : X k i
    · exact Or.inl ⟨a,x⟩
    · exact Or.inr (fun e => x (e.mpr t))

/-- 对既定的一对输入，只需两个定向掩码。 -/
theoremₛ negligible_iff_l (X Y : Mask) :
    Negligible_l X Y ↔ ∀ T, Same_l T X Y := by
  refine ⟨fun h => h.same_l,fun all p => ?_⟩
  let L : Mask := fun k i => X k i ∧ ¬ Y k i
  let R : Mask := fun k i => Y k i ∧ ¬ X k i
  obtain ⟨a,h⟩ := all L (2*p)
  obtain ⟨b,g⟩ := all R (2*p)
  refine ⟨a+b,fun k l => ?_⟩
  let n := size_l k
  have x := (h k (by omega) n (Nat.le_refl _)).1
  have y := (g k (by omega) n (Nat.le_refl _)).2
  have count (A B : Mask) (m : Mask) (eq : m = fun k i => A k i ∧ ¬ B k i) :
      kept_l m A k n = tally_l (m k) n ∧ kept_l m B k n = 0 := by
    subst m
    have yes : (fun i => (A k i ∧ ¬ B k i) ∧ A k i) = fun i => A k i ∧ ¬ B k i :=
      funext fun i => propext ⟨And.left,fun v => ⟨v,v.1⟩⟩
    have no : (fun i => (A k i ∧ ¬ B k i) ∧ B k i) = fun _ => False :=
      funext fun i => propext (iff_of_false (fun v => v.1.2 v.2) id)
    simp only [kept_l,yes,no,tally_empty_l,and_self]
  rw [(count X Y L rfl).1,(count X Y L rfl).2,Nat.mul_assoc] at x
  rw [(count Y X R rfl).1,(count Y X R rfl).2,Nat.mul_assoc] at y
  have le := tally_cover_l (P := fun i => ¬ (X k i ↔ Y k i)) (Q := L k) (R := R k) (by
    intro i bad
    by_cases v : X k i
    · exact Or.inl ⟨v,fun yes => bad (iff_of_true v yes)⟩
    · exact Or.inr ⟨Classical.byContradiction (fun no => bad (iff_of_false v no)),v⟩) n
  apply Nat.le_trans (Nat.mul_le_mul_left p le)
  rw [Nat.mul_add]
  omega

defₛ candidates_l (T : Mask) (p : Nat) : Mask := fun k => Flagged_l (T k) k p

theoremₛ candidate_width_l (T : Mask) (p : Nat) : Narrow_l (candidates_l T p) :=
  ⟨2*p*p,fun _ => width_l _ _ _⟩

/-- 下界的对偶表述。给出一个没被候选窄集覆盖的无限目标，就能做出两份
所有预设测试都无法分辨、却在无穷多整段上逐位相反的输入。 -/
theoremₛ separating_to_cover_l {F : I → Mask} (h : Separates_l F) :
    StarCover_l (fun t : I × Nat => candidates_l (F t.1) t.2) := by
  refine ⟨fun _ => candidate_width_l _ _,fun W inf => ?_⟩
  apply Classical.byContradiction
  intro miss
  let H (k : Nat) := ∃ j, j < k+1 ∧ W k j
  have select k : ∃ j, H k → j < k+1 ∧ W k j := by
    by_cases p : H k
    · exact p.imp fun _ v _ => v
    · exact ⟨0,fun t => (p t).elim⟩
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice select
  let X : Mask := fun k j => H k ∧ positive_l (f k) j
  let Y : Mask := fun k j => H k ∧ ¬ positive_l (f k) j
  have invisible i : Same_l (F i) X Y := by
    intro p
    have nope : ¬ Infinite_l (fun k j => W k j ∧ candidates_l (F i) p k j) :=
      fun v => miss ⟨(i,p),v⟩
    obtain ⟨b,t⟩ := not_often_l nope
    refine ⟨b,fun k l n len => ?_⟩
    by_cases row : H k
    · have stop : ¬ Flagged_l (F i k) k p (f k) := fun v =>
        t _ l ⟨_,(ok k row).1,(ok k row).2,v⟩
      simp only [kept_l,X,Y,row,true_and]
      exact Classical.byContradiction fun bad => stop ⟨n,len,bad⟩
    · simp only [kept_l,X,Y,row,false_and,Near_l]
      omega
  obtain ⟨b,bd⟩ := h X Y invisible 2
  obtain ⟨k,l,row⟩ := inf b
  have all : (fun i => ¬ (X k i ↔ Y k i)) = fun _ => True := by
    funext i
    have a : H k := row
    by_cases m : positive_l (f k) i <;> simp [X,Y,a,m]
  have t := bd k l
  rw [all,tally_full_l] at t
  have pos : 0 < size_l k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  omega

private def height_l (k : Nat) := 2^(size_l k)

private theorem height_ge_l (k : Nat) : k ≤ height_l k := by
  have a : 0 < 2^k := Nat.pow_pos (by decide)
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ a) (Nat.le_of_lt Nat.lt_two_pow_self))

private theorem height_mono_l {k b} (l : k < b) : height_l k ≤ height_l b := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt l)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul le le)

private noncomputable def pack_l (S : Bits) (k : Nat) := code_l (fun i _ => S i) (size_l k) 0

private theorem unpack_l {P Q : Bits} {k} (e : pack_l P k = pack_l Q k) :
    ∀ i, i < size_l k → (P i ↔ Q i) := by
  intro i l
  let T (j x : Nat) := if x = 0 then P j else Q j
  have a n : code_l T n 0 = code_l (fun j _ => P j) n 0 ∧
      code_l T n 1 = code_l (fun j _ => Q j) n 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp only [code_l,ih.1,ih.2,T,ite_true,Nat.one_ne_zero,ite_false,and_self]
  have eq := (a (size_l k)).1.trans (e.trans (a (size_l k)).2.symm)
  simpa [T] using code_agree_l eq i l

/-- 第 j 张掩码解读该行从左数第 j 个位置所编码的有限词。 -/
defₛ test_l (A : Mask) (j : Nat) : Mask := fun k t =>
  ∃ S : Bits, A (height_l k) (pack_l S k) ∧
    tally_l (A (height_l k)) (pack_l S k) = j ∧ S t

private theorem test_prefix_l {A : Mask} {S : Bits} {k j}
    (hit : A (height_l k) (pack_l S k)) (r : tally_l (A (height_l k)) (pack_l S k) = j) :
    ∀ t, t < size_l k → (test_l A j k t ↔ S t) := by
  intro t l
  refine ⟨fun ⟨Q,w,v,u⟩ => ?_,fun p => ⟨S,hit,r,p⟩⟩
  exact (unpack_l (same_rank_l w hit (v.trans r.symm)) _ l).mp u

private theorem kept_agree_l {S T : Mask} {k n} (e : ∀ t, t < size_l k → (S k t ↔ T k t))
    (l : n ≤ size_l k) (X : Mask) : kept_l S X k n = kept_l T X k n := by
  unfold kept_l
  exact Nat.le_antisymm
    (tally_mono_l fun i s p => ⟨(e i (Nat.lt_of_lt_of_le s l)).mp p.1,p.2⟩)
    (tally_mono_l fun i s p => ⟨(e i (Nat.lt_of_lt_of_le s l)).mpr p.1,p.2⟩)

/-- 上界。对任意目标测试和无限段集，必有一张解码表在无穷多目标段
逐位复现测试。三角阵高度只用来索引有限词，不要求计算时展开整行。 -/
theoremₛ cover_hits_l {A : I → Mask} (h : StarCover_l A) (T : Mask)
    {P : Bits} (inf : Often_l P) :
    ∃ i j, Often_l (fun k => P k ∧ ∀ t, t < size_l k → (test_l (A i) j k t ↔ T k t)) := by
  let W : Mask := fun n t => ∃ k, P k ∧ height_l k = n ∧ pack_l (T k) k = t
  have wild : Infinite_l W := by
    intro b
    obtain ⟨k,l,p⟩ := inf b
    exact ⟨_,Nat.le_trans l (height_ge_l k),pack_l (T k) k,
      Nat.lt_succ_of_lt (code_lt_l _ _ _),k,p,rfl,rfl⟩
  obtain ⟨i,hits⟩ := h.2 _ wild
  obtain ⟨m,lim⟩ := h.1 i
  let Q j k := P k ∧ ∀ t, t < size_l k → (test_l (A i) j k t ↔ T k t)
  have yes : Often_l (fun k => ∃ j, j < m ∧ Q j k) := by
    intro b
    obtain ⟨n,l,t,hi,⟨k,p,rfl,rfl⟩,hit⟩ := hits (height_l b+1)
    have kb := Nat.le_of_not_lt fun t => Nat.not_succ_le_self _ (Nat.le_trans l (height_mono_l t))
    have small := Nat.lt_of_lt_of_le (tally_lt_l hit hi) (lim _)
    exact ⟨k,kb,_,small,p,test_prefix_l hit rfl⟩
  obtain ⟨j,_,v⟩ := Often_l.finite_l (p := Q) yes
  exact ⟨i,j,v⟩

theoremₛ cover_to_separating_l {A : I → Mask} (h : StarCover_l A) :
    Separates_l (fun z : I × Nat => test_l (A z.1) z.2) := by
  intro X Y old
  apply (negligible_iff_l _ _).mpr
  intro T p
  apply Classical.byContradiction
  intro fail
  let P k := ∃ n, n ≤ size_l k ∧
      ¬ Near_l p (size_l k) (kept_l T X k n) (kept_l T Y k n)
  have inf : Often_l P := by
    intro b
    apply Classical.byContradiction
    intro no
    exact fail ⟨b,fun k l n s => Classical.byContradiction fun bad => no ⟨k,l,n,s,bad⟩⟩
  obtain ⟨i,j,v⟩ := cover_hits_l h T inf
  obtain ⟨b,ok⟩ := old (i,j) p
  obtain ⟨k,l,⟨n,s,bad⟩,eq⟩ := v b
  apply bad
  rw [← kept_agree_l eq s X,← kept_agree_l eq s Y]
  exact ok k l n s

/-- 不使用基数编码。对可吸收可数因子的任何指标集，
存在充分固定掩码族当且仅当存在 EDfin 的星覆盖。 -/
theoremₛ cost_l (q : I → I × Nat) (onto : Function.Surjective q) :
    (∃ F : I → Mask, Separates_l F) ↔ ∃ A : I → Mask, StarCover_l A := by
  constructor
  · rintro ⟨F,s⟩
    have d := separating_to_cover_l s
    refine ⟨fun i => candidates_l (F (q i).1) (q i).2,⟨fun i => d.1 (q i),?_⟩⟩
    intro X inf
    obtain ⟨t,v⟩ := d.2 X inf
    obtain ⟨i,rfl⟩ := onto t
    exact ⟨i,v⟩
  · rintro ⟨A,h⟩
    refine ⟨fun i => test_l (A (q i).1) (q i).2,fun X Y ok => cover_to_separating_l h X Y ?_⟩
    intro t
    obtain ⟨i,rfl⟩ := onto t
    exact ok i

theoremₛ not_countable_l (T : Nat → Mask) : ¬ Separates_l T := by
  intro yes
  obtain ⟨X,D,_,same,e⟩ := hidden_l T
  have h := yes (X (fun _ => True)) (X (fun _ => False)) (fun i => same _ _ _)
  obtain ⟨k,v⟩ := (e _ _).mp (h.same_l D)
  exact (v k (Nat.le_refl _)).mp trivial

end YesMetaZFC.SetTheory.Supertasks.Masks
