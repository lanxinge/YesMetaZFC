import YesMetaZFC.Model.Forcing.Applications.Laver.Decision

/-! # 前缀的分离

第 k 个后继只需避开先前的 k 个答案。先取一批能见证有限二分的
查询，再把各后继的批次合并。这里不对纯加强链直接取交。
-/

namespace YesMetaZFC.Model.Forcing.Laver.Tree
universe u
variable {I : Ideal} {X : Type u} {U : Queries I X} {T S : Tree I}

/-- 每次纯加强后，仍能纯决定任一给定的可数批次。 -/
def Rich (T : Tree I) (U : Queries I X) : Prop :=
  ∀ S : Tree I, S.Pure T → ∀ J, Small J → ∃ R : Tree I, R.Pure S ∧ R.Dec U J

theorem Rich.down (r : T.Rich U) (h : S.Pure T) : S.Rich U :=
  fun _ q => r _ (q.trans h)

/-- 若同干加强能给出的答案始终相容，它们就给出了一个旧答案。
把该答案的反例局部化后再纯决定，就会在某一位分歧。 -/
theoremₛ Rich.fork_l (r : T.Rich U) (h : T.New U) :
    ∃ i, ∃ L R : Tree I, L.Pure T ∧ R.Pure T ∧ L.Fix U i True ∧ R.Fix U i False := by
  let b (i : X) := ∃ R : Tree I, R.Pure T ∧ (U i).mem R
  obtain ⟨Q, q, J, cj, a⟩ := localize_l T (fun R i => R.Fix U i (¬b i))
    (fun _ _ e _ f => f.down e) (h.diff_l b)
  obtain ⟨R, t, d⟩ := r Q q J cj
  obtain ⟨S, s, i, m, f⟩ := a R t
  have e := (d i m S s).symm.trans (f S (.refl _))
  have y : b i := Classical.byContradiction fun n => n ⟨R, t.trans q, e.mpr n⟩
  obtain ⟨L, l, u⟩ := y
  have no : ¬(U i).mem R := fun v => e.mp v ⟨L, l, u⟩
  exact ⟨i, L, R, l, t.trans q, fun _ z => iff_true_intro ((U i).lower z u),
    fun _ z => (d i m _ z).trans (iff_false_intro no)⟩

/-- 先固定查询批次，再任给至多 k 个需要避开的答案。 -/
private def Offers (T : Tree I) (U : Queries I X) (k : Nat) (J : X → Prop) : Prop :=
  ∀ B : List (X → Prop), B.length ≤ k →
    ∃ R : Tree I, R.Pure T ∧ ∀ b ∈ B, ∃ i, J i ∧ R.Fix U i (¬b i)

private theorem Offers.up {J K : X → Prop} {k} (a : Offers T U k J)
    (e : ∀ i, J i → K i) : Offers T U k K := by
  intro B l
  obtain ⟨R, h, g⟩ := a B l
  refine ⟨R, h, ?_⟩
  intro b m
  obtain ⟨i, v, f⟩ := g b m
  exact ⟨i, e i v, f⟩

private theorem Rich.offers_l (r : T.Rich U) (h : T.New U) (k : Nat) :
    ∃ J, Small J ∧ Offers T U k J := by
  induction k generalizing T with
  | zero =>
    refine ⟨_, Small.empty_l, ?_⟩
    intro B l
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    subst B
    exact ⟨T, .refl _, by simp⟩
  | succ k ih =>
    obtain ⟨i, L, R, l, t, yes, no⟩ := r.fork_l h
    obtain ⟨A, a, p⟩ := ih (r.down l) (h.down l.1)
    obtain ⟨B, b, q⟩ := ih (r.down t) (h.down t.1)
    refine ⟨_, (Small.one_l i).join_l (a.join_l b), ?_⟩
    intro C len
    cases C with
    | nil => exact ⟨T, .refl _, by simp⟩
    | cons c C =>
      have n := Nat.le_of_succ_le_succ len
      by_cases e : c i
      · obtain ⟨S, s, g⟩ := q C n
        refine ⟨S, s.trans t, ?_⟩
        intro d m
        rcases List.mem_cons.mp m with rfl | z
        · exact ⟨i, Or.inl rfl, fun _ u => (no.down s.1 _ u).trans
            (iff_of_false id (fun a => a e))⟩
        · obtain ⟨j, v, w⟩ := g d z
          exact ⟨j, Or.inr (Or.inr v), w⟩
      · obtain ⟨S, s, g⟩ := p C n
        refine ⟨S, s.trans l, ?_⟩
        intro d m
        rcases List.mem_cons.mp m with rfl | z
        · exact ⟨i, Or.inl rfl, fun _ u => (yes.down s.1 _ u).trans (iff_of_true trivial e)⟩
        · obtain ⟨j, v, w⟩ := g d z
          exact ⟨j, Or.inr (Or.inl v), w⟩

/-- 每个后继或者已经阻止纯决定，或者能在统一批次上避开旧答案。 -/
private def Ready (T : Tree I) (U : Queries I X) (k : Nat) (J : X → Prop) : Prop :=
  (∃ R : Tree I, R.Pure T ∧ R.Block U J) ∨ (T.Rich U ∧ Offers T U k J)

private theorem ready_l (h : T.New U) (k : Nat) : ∃ J, Small J ∧ Ready T U k J := by
  by_cases r : T.Rich U
  · obtain ⟨J, cj, p⟩ := r.offers_l h k
    exact ⟨J, cj, Or.inr ⟨r, p⟩⟩
  · apply Classical.byContradiction
    intro n
    apply r
    intro S s J cj
    apply Classical.byContradiction
    intro d
    exact n ⟨J, cj, Or.inl ⟨S, s, fun R a b => d ⟨R, a, b⟩⟩⟩

private theorem Ready.up {J K : X → Prop} {k} (e : ∀ i, J i → K i)
    (a : Ready T U k J) : Ready T U k K := by
  rcases a with ⟨R, s, b⟩ | ⟨r, o⟩
  · exact Or.inl ⟨R, s, b.up e⟩
  · exact Or.inr ⟨r, o.up e⟩

/-- 在命题内依次选取。第 k 步只读先前 k 项，不选取全局规范代表。 -/
private theorem greedy_l {Y : Type} {B : Type u} (v : Y → B)
    (P : Nat → Y → List B → Prop)
    (step : ∀ k L, L.length ≤ k → ∃ y, P k y L) :
    ∃ f : Nat → Y, ∀ k, P k (f k) (List.ofFn (fun j : Fin k => v (f j.val))) := by
  let L (k : Nat) (a : ∀ j, j < k → Y) := List.ofFn (fun j : Fin k => v (a j.val j.isLt))
  have ex (k : Nat) (a : ∀ j, j < k → Y) := step k (L k a) (by simp [L])
  obtain ⟨F, h⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (ex k)
  let f := Nat.lt_wfRel.wf.fix (C := fun _ => Y) F
  refine ⟨f, fun k => ?_⟩
  have eq : f k = F k (fun j _ => f j) := WellFounded.fix_eq _ F k
  rw [eq]
  exact h k _

/-- 同干加强无法决定这一批查询。否则任一保留后继都得给出同一答案，
但预先的避让使得至多能保留一个后继。 -/
theoremₛ New.block_l (h : T.New U) :
    ∃ Q : Tree I, Q.Pure T ∧ ∃ J, Small J ∧ Q.Block U J := by
  classical
  obtain ⟨J, cj, d⟩ := Small.collect_l (A := T.Kids)
    (F := fun k m => Ready (T.cut m) U k)
    (fun k m => ready_l (h.down (cut_sub_l m)) k)
    (fun _ _ _ _ => Ready.up)
  let v (R : Tree I) (i : X) := (U i).mem R
  let P (k : Nat) (R : Tree I) (B : List (X → Prop)) :=
    ∀ m : T.Kids k, R.Pure (T.cut m) ∧
      (R.Block U J ∨ (R.Dec U J ∧ ∀ b ∈ B, ∃ i, J i ∧ ¬(v R i ↔ b i)))
  have step (k) (B : List (X → Prop)) (len : B.length ≤ k) : ∃ R, P k R B := by
    by_cases m : T.Kids k
    · rcases d k m with ⟨R, s, g⟩ | ⟨r, o⟩
      · exact ⟨R, fun _ => ⟨s, Or.inl g⟩⟩
      · obtain ⟨S, s, a⟩ := o B len
        obtain ⟨R, t, b⟩ := r _ s J cj
        refine ⟨R, fun _ => ⟨t.trans s, Or.inr ⟨b, ?_⟩⟩⟩
        intro z e
        obtain ⟨i, hi, f⟩ := a z e
        refine ⟨i, hi, fun eq => ?_⟩
        exact iff_not_self (eq.symm.trans (f R t.1))
    · exact ⟨T, fun z => False.elim (m z)⟩
  obtain ⟨F, a⟩ := greedy_l v P step
  obtain ⟨Q, q, _, back⟩ := paste_l (T := T) (A := T.Kids) (T.split T.root) (fun k _ => F k)
    (fun k m => (a k m).1.1.trans (cut_sub_l m)) (fun k m => (a k m).1.2)
  refine ⟨Q, q, J, cj, ?_⟩
  intro S s dec
  have each (k) (m : S.Kids k) :
      (∀ i, J i → (v S i ↔ v (F k) i)) ∧
      ∀ j, j < k → ∃ i, J i ∧ ¬(v (F k) i ↔ v (F j) i) := by
    have e := s.2.trans q.2
    have n : S.mem (T.stem ++ [k]) := e ▸ m
    obtain ⟨u, g⟩ := back k (s.1 n)
    have c : (S.cut m).Pure (F k) := by
      refine ⟨fun t w => g t (s.1 w.1) ?_, ?_⟩
      · rw [← e]; exact w.2
      · exact (congrArg (fun z => z ++ [k]) e).trans (a k u).1.2.symm
    rcases (a k u).2 with block | ⟨det, diff⟩
    · exact False.elim (block _ c (dec.down (cut_sub_l m)))
    refine ⟨fun i z => (dec i z _ (cut_sub_l m)).symm.trans (det i z _ c.1), ?_⟩
    intro j l
    exact diff _ (List.mem_ofFn.mpr ⟨⟨j, l⟩, rfl⟩)
  have absurdPair (j k) (u : S.Kids j) (w : S.Kids k) (lt : j < k) : False := by
    obtain ⟨i, z, ne⟩ := (each k w).2 j lt
    exact ne (((each k w).1 i z).symm.trans ((each j u).1 i z))
  obtain ⟨j, u, _⟩ := (S.split S.root).other 0
  obtain ⟨k, w, ne⟩ := (S.split S.root).other j
  exact (Nat.lt_or_gt_of_ne ne).elim (absurdPair k j w u) (absurdPair j k u w)

end YesMetaZFC.Model.Forcing.Laver.Tree
