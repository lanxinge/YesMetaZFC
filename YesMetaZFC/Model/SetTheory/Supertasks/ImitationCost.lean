import YesMetaZFC.Model.SetTheory.Supertasks.Imitate

/-! # 用有限循环置换检测共同逼近的最大规模

宽度 w 的末半段有 w 种循环移位。两种不同的移位整段逐项不同，
因此若前 2w 步的错误不超过五分之一，可以唯一复原目标值。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Selectors Masks Classical
universe u

def rotate_l (w j i : Nat) :=
  if i < w then i else if i < 2*w then
    (if i+j < 2*w then i+j else i+j-w)
  else i

theoremₛ rotate_inj_l {w j} (fit : j < w) : Function.Injective (rotate_l w j) := by
  intro x y
  unfold rotate_l
  split <;> split <;> repeat first | split | omega

theoremₛ rotate_onto_l {w j} (fit : j < w) : Function.Surjective (rotate_l w j) := by
  intro y
  by_cases l : y < w
  · exact ⟨y,ite_eq_left l⟩
  by_cases h : y < 2*w
  · refine ⟨if w+j ≤ y then y-j else y+w-j,?_⟩
    split <;> unfold rotate_l <;> repeat first | split | omega
  · exact ⟨y,by simp [rotate_l,l,h]⟩

theoremₛ rotate_works_l {w j} (fit : j < w) :
    Realizes_l 10 (fun _ => False) (rotate_l w j) := by
  refine ⟨⟨rotate_inj_l fit,fun i => ?_⟩,funext fun x =>
    propext (iff_of_false ((surj_iff_empty_l _).mp (rotate_onto_l fit) _) id)⟩
  unfold rotate_l
  repeat first | split | omega

theoremₛ rotate_disjoint_l {w j k i} (a : j < w) (b : k < w) (ne : j ≠ k)
    (l : w ≤ i) (h : i < 2*w) : rotate_l w j i ≠ rotate_l w k i := by
  simp only [rotate_l,Nat.not_lt_of_ge l,ite_false,h,ite_true]
  split <;> split <;> omega

private theorem last_half_l (w : Nat) :
    tally_l (fun i => w ≤ i) (2*w) = w := by
  have eq n : tally_l (fun i => w ≤ i) n = n-w := by
    induction n with
    | zero => simp [tally_l]
    | succ n ih => rw [tally_l,ih]; split <;> omega
  rw [eq]
  omega

defₛ Reads_l (r : Plan) (w j : Nat) : Prop :=
  j < w ∧ 5 * mismatches_l r (rotate_l w j) (2*w) ≤ 2*w

theoremₛ Reads_l.unique_l {w j k : Nat} {r} (p : Reads_l r w j) (q : Reads_l r w k) : j = k := by
  apply Classical.byContradiction
  intro ne
  have l : tally_l (fun i => w ≤ i) (2*w) ≤
      mismatches_l r (rotate_l w j) (2*w) + mismatches_l r (rotate_l w k) (2*w) := by
    let A i := r i ≠ rotate_l w j i
    let B i := r i ≠ rotate_l w k i
    apply Nat.le_trans _ (tally_cover_l (P := fun i => A i ∨ B i) (Q := A) (R := B)
      (fun _ v => v) _)
    apply tally_mono_l
    intro i hi li
    by_cases yes : r i = rotate_l w j i
    · exact Or.inr (fun eq => rotate_disjoint_l p.1 q.1 ne li hi (yes.symm.trans eq))
    · exact Or.inl yes
  rw [last_half_l] at l
  have a := p.1
  have b := p.2
  have c := q.2
  omega

/-- 反向只使用十进一出的原罐子和清空终态。 -/
theoremₛ predict_of_empty_l {I : Type u}
    (possible : ∀ (L : I → Plan) (G : I → Nat → Plan), (∀ i, Long_l (L i)) →
      (∀ i n, Realizes_l 10 (fun _ => False) (G i n)) →
      ∃ r, ∀ i, Imitates_l r (L i) (G i)) : Predict_l I := by
  intro P v b inf bd
  let W n := b n + n + 1
  let val i n := if P i n then v i n else 0
  let G i n := rotate_l (W n) (val i n)
  let L i n := if P i n then 2 * W n else 0
  have good i n : val i n < W n := by
    unfold val W
    split
    · next p => have := bd i n p; omega
    · omega
  have long i : Long_l (L i) := by
    intro m
    obtain ⟨n,l,p⟩ := inf i m
    exact ⟨n,l,by simp only [L,p,ite_true,W]; omega⟩
  obtain ⟨r,imitate⟩ := possible L G long (fun i n => rotate_works_l (good i n))
  have decode n : ∃ a, ∀ j, Reads_l r (W n) j → a = j := by
    by_cases yes : ∃ j, Reads_l r (W n) j
    · obtain ⟨k,h⟩ := yes
      exact ⟨_,fun _ p => h.unique_l p⟩
    · exact ⟨0,fun j p => (yes ⟨j,p⟩).elim⟩
  obtain ⟨a,ok⟩ := Classical.axiomOfChoice decode
  refine ⟨a,fun i m => ?_⟩
  obtain ⟨n,l,t,h⟩ := imitate i 5 (m+1)
  have p : P i n := by
    apply Classical.byContradiction
    intro no
    simp [L,no] at t
  have read : Reads_l r (W n) (val i n) := by
    refine ⟨good _ _,?_⟩
    simpa only [L,p,ite_true,G] using h
  exact ⟨n,by omega,p,(ok _ _ read).trans (ite_eq_left p)⟩

theoremₛ predict_of_imitate_l {I : Type u} (possible : CanImitate_l I) : Predict_l I := by
  apply predict_of_empty_l
  intro L G big t
  have base : Realizes_l 10 (fun _ => False) (rotate_l 1 0) := rotate_works_l (by decide)
  obtain ⟨r,_,w⟩ := possible _ _ _ base L G big t
  exact ⟨r,w⟩

theoremₛ imitate_iff_predict_l (I : Type u) : CanImitate_l I ↔ Predict_l I :=
  ⟨predict_of_imitate_l,imitate_of_predict_l⟩

/-- 对任意无限基数的指标，统一逼近的界正好是 non*(EDfin)。 -/
theoremₛ imitate_iff_small_l {I : Type u} (q : I → List I × Nat) (onto : Function.Surjective q) :
    CanImitate_l I ↔ Small_l I :=
  (imitate_iff_predict_l I).trans (selector_iff_l q onto).symm

end YesMetaZFC.SetTheory.Supertasks.Urn
