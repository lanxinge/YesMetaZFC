import YesMetaZFC.Model.Forcing.Applications.Laver.Separate

/-! # 逐层融合与可数近似

在整个层上同时阻止决定，故无需为节点选择全局编号。
第 n 步保留深度至 n 的节点，深度为 n 的直接后继自此固定。
-/

namespace YesMetaZFC.Model.Forcing.Laver.Tree
universe u
variable {I : Ideal} {X : Type u} {U : Queries I X} {T : Tree I}

private def Keep (T Q : Tree I) (n : Nat) : Prop :=
  ∀ t, T.mem t → t.length ≤ T.stem.length + n → Q.mem t

private def Stop (Q : Tree I) (U : Queries I X) (n : Nat) (J : X → Prop) : Prop :=
  ∀ R : Tree I, R.Sub Q → R.stem.length = Q.stem.length + n → ¬ R.Dec U J

private theorem layer_l (h : T.New U) (n : Nat) :
    ∃ Q : Tree I, Q.Pure T ∧ Keep T Q n ∧ ∃ J, Small J ∧ Stop Q U n J := by
  induction n generalizing T with
  | zero =>
    obtain ⟨Q, q, J, c, b⟩ := h.block_l
    refine ⟨Q, q, ?_, J, c, ?_⟩
    · intro t m l
      have e := (T.above m).eq_of_length_le l
      rw [← e, ← q.2]
      exact Q.root
    · intro R r e
      exact b R ⟨r, (r.stem.eq_of_length_le (Nat.le_of_eq e)).symm⟩
  | succ n ih =>
    have ex (k) (m : T.Kids k) := ih (h.down (cut_sub_l m))
    obtain ⟨F, f⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (ex k)
    obtain ⟨J, cj, b⟩ := Small.collect_l (A := T.Kids)
      (F := fun k a => Stop (F k a) U n)
      (fun k a => (f k a).2.2)
      (fun _ _ _ _ e g R r l d => g R r l (d.restrict e))
    obtain ⟨Q, q, inc, back⟩ := paste_l (T := T) (A := T.Kids) (T.split T.root) F
      (fun k a => (f k a).1.1.trans (cut_sub_l a)) (fun k a => (f k a).1.2)
    refine ⟨Q, q, ?_, J, cj, ?_⟩
    · intro t m l
      by_cases e : t = T.stem
      · rw [e, ← q.2]; exact Q.root
      obtain ⟨k, g⟩ := first_l (T.above m) e
      have a := T.closed m (List.prefix_append _ _) g
      apply inc k a
      apply (f k a).2.1 t ⟨m, g⟩
      change t.length ≤ (T.stem ++ [k]).length + n
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro R r l
      rw [q.2] at l
      obtain ⟨k, g⟩ := first_l (r.trans q.1).stem (by intro e; rw [e] at l; omega)
      obtain ⟨a, d⟩ := back k (Q.closed (r R.root) (by rw [q.2]; exact List.prefix_append _ _) g)
      apply b k a R (fun t m => d t (r m) (g.trans (R.above m)))
      rw [(f k a).1.2]
      change R.stem.length = (T.stem ++ [k]).length + n
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem stems_l (F : Nat → Tree I) (p : ∀ n, (F (n+1)).Pure (F n)) (n : Nat) :
    (F n).stem = (F 0).stem := by
  induction n with
  | zero => rfl
  | succ n ih => exact (p n).2.trans ih

private theorem fusion_l (F : Nat → Tree I)
    (step : ∀ n, (F (n+1)).Pure (F n) ∧ Keep (F n) (F (n+1)) n) :
    ∃ Q : Tree I, ∀ n, Q.Sub (F n) := by
  have stem := stems_l F (fun n => (step n).1)
  have sub (m n : Nat) (e : m ≤ n) : (F n).Sub (F m) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
    clear e
    induction k with
    | zero => exact .refl _
    | succ k ih => exact (step (m+k)).1.1.trans ih
  let M := fun t => ∀ n, (F n).mem t
  have stable (t : Node) (n : Nat) (l : t.length ≤ n) (a : (F n).mem t) : M t := by
    intro m
    rcases Nat.le_total m n with e | e
    · exact sub m n e a
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
    clear e
    induction k with
    | zero => exact a
    | succ k ih => exact (step (n+k)).2 t ih (by omega)
  have split : ∀ {t}, M t → I.Pos (fun k => M (t ++ [k])) := by
    intro t m
    apply ((F (t.length+1)).split (m _)).up
    intro k h
    exact stable _ _ (by simp) h
  have root : M (F 0).stem := fun n => stem n ▸ (F n).root
  have closed : ∀ {s t}, M t → (F 0).stem <+: s → s <+: t → M s :=
    fun {_ _} m a b n => (F n).closed (m n) (by rw [stem]; exact a) b
  exact ⟨⟨(F 0).stem, M, root, fun m => (F 0).above (m 0), closed, split⟩, fun n _ h => h n⟩

/-- 一个不能被整体决定的名字，必有可数批查询在某棵子树上永远无法同时决定。 -/
theoremₛ New.obstruction_l (h : T.New U) :
    ∃ Q : Tree I, Q.Sub T ∧ ∃ J, Small J ∧ ∀ R : Tree I, R.Sub Q → ¬ R.Dec U J := by
  let C := {S : Tree I // S.Sub T}
  have ex (n : Nat) (S : C) : ∃ Q : C, Q.val.Pure S.val ∧ Keep S.val Q.val n ∧
      ∃ J, Small J ∧ Stop Q.val U n J := by
    obtain ⟨R, p, a⟩ := layer_l (h.down S.property) n
    exact ⟨⟨R, p.1.trans S.property⟩, p, a⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun n => Classical.axiomOfChoice (ex n)
  let f : Nat → C := Nat.rec ⟨T, .refl _⟩ g
  let F := fun n => (f n).val
  have st (n : Nat) : (F (n+1)).Pure (F n) ∧ Keep (F n) (F (n+1)) n ∧
      ∃ J, Small J ∧ Stop (F (n+1)) U n J := hg n (f n)
  obtain ⟨Q, q⟩ := fusion_l F (fun n => ⟨(st n).1, (st n).2.1⟩)
  obtain ⟨J, cj, b⟩ := Small.collect_l (A := fun _ => True)
    (F := fun n _ => Stop (F (n+1)) U n)
    (fun n _ => (st n).2.2)
    (fun _ _ _ _ e g R r l d => g R r l (d.restrict e))
  refine ⟨Q, q 0, J, cj, ?_⟩
  intro R r
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (r.trans (q 0)).stem.length_le
  have stem := stems_l F (fun n => (st n).1)
  exact b n trivial R (r.trans (q (n+1))) (e.trans (congrArg (fun t : Node => t.length + n) (stem (n+1)).symm))

/-- 纯偏序形式的可数近似定理。对每个地面可数批次稠密可决定，
推出全部正则开查询在同一条件下稠密可决定。 -/
theoremₛ approximation_l (T : Tree I) (U : Queries I X)
    (h : ∀ J, Small J → (order_l I).Dense_below_l (fun R => R.Dec U J) T) :
    (order_l I).Dense_below_l (fun R => R.Dec U (fun _ => True)) T := by
  intro S s
  apply Classical.byContradiction
  intro n
  have bad : S.New U := fun R r d => n ⟨R, r, d⟩
  obtain ⟨Q, q, J, cj, b⟩ := bad.obstruction_l
  obtain ⟨R, r, d⟩ := h J cj Q (q.trans s)
  exact b R r d

end YesMetaZFC.Model.Forcing.Laver.Tree
