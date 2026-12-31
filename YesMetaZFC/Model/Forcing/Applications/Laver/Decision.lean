import YesMetaZFC.Model.Forcing.Applications.Laver.Tree
import YesMetaZFC.Model.Forcing.Boolean.Completion
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 可数批正则开查询及其在纯加强下的局部化 -/

namespace YesMetaZFC.Model.Forcing.Laver
open Logic.Arithmetic.NatPairing
universe u
variable {X : Type u}

/-- 允许空集，用部分枚举表述至多可数。 -/
def Small (A : X → Prop) : Prop :=
  ∃ e : Nat → Option X, ∀ x, A x → ∃ n, e n = some x

namespace Small

theoremₛ empty_l : Small (fun _ : X => False) :=
  ⟨fun _ => none, fun _ h => False.elim h⟩

theoremₛ one_l (i : X) : Small (fun x => x = i) :=
  ⟨fun _ => some i, fun _ e => ⟨0, congrArg some e.symm⟩⟩

theoremₛ join_l {A B : X → Prop} (a : Small A) (b : Small B) :
    Small (fun x => A x ∨ B x) := by
  obtain ⟨e, h⟩ := a
  obtain ⟨f, g⟩ := b
  refine ⟨fun n => if (unpair_l n).1 = 0 then e (unpair_l n).2 else f (unpair_l n).2, ?_⟩
  rintro x (hx|hx)
  · obtain ⟨n, hn⟩ := h x hx
    exact ⟨pair_l 0 n, by simp [unpair_pair_l, hn]⟩
  · obtain ⟨n, hn⟩ := g x hx
    exact ⟨pair_l 1 n, by simp [unpair_pair_l, hn]⟩

/-- 后继可依赖于存活证明。统一上界不需要为不存在的后继选取见证。 -/
theoremₛ collect_l {A : Nat → Prop} {F : ∀ k, A k → (X → Prop) → Prop}
    (h : ∀ k a, ∃ J, Small J ∧ F k a J)
    (up : ∀ k a J K, (∀ i, J i → K i) → F k a J → F k a K) :
    ∃ J, Small J ∧ ∀ k a, F k a J := by
  classical
  have ex (k : Nat) : ∃ J, Small J ∧ ∀ a, F k a J := by
    by_cases a : A k
    · obtain ⟨J, s, g⟩ := h k a
      exact ⟨J, s, fun _ => g⟩
    · exact ⟨_, empty_l, fun b => False.elim (a b)⟩
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice ex
  obtain ⟨e, he⟩ := Classical.axiomOfChoice (fun k => (hL k).1)
  refine ⟨fun i => ∃ k, L k i, ⟨fun n => e (unpair_l n).1 (unpair_l n).2, ?_⟩,
    fun k a => up k a _ _ (fun _ z => ⟨k, z⟩) ((hL k).2 a)⟩
  rintro i ⟨k, m⟩
  obtain ⟨n, h⟩ := he k i m
  exact ⟨pair_l k n, by simp only [unpair_pair_l, h]⟩

end Small

variable {I : Ideal}

abbrev Queries (I : Ideal) (X : Type u) := X → (Tree.order_l I).RO_l

namespace Tree

/-- 在所有加强上同值。假答案要求其下无正见证。 -/
def Fix (T : Tree I) (U : Queries I X) (i : X) (b : Prop) : Prop :=
  ∀ S : Tree I, S.Sub T → ((U i).mem S ↔ b)

def Dec (T : Tree I) (U : Queries I X) (J : X → Prop) : Prop :=
  ∀ i, J i → T.Fix U i ((U i).mem T)

def Block (T : Tree I) (U : Queries I X) (J : X → Prop) : Prop :=
  ∀ S : Tree I, S.Pure T → ¬S.Dec U J

/-- 条件下没有加强能把所有查询同时固定。 -/
def New (T : Tree I) (U : Queries I X) : Prop :=
  ∀ S : Tree I, S.Sub T → ¬S.Dec U (fun _ => True)

variable {U : Queries I X} {T R S : Tree I} {J K : X → Prop} {i : X} {b : Prop}

theorem Fix.down (h : T.Fix U i b) (s : S.Sub T) : S.Fix U i b :=
  fun R r => h R (r.trans s)

theorem Dec.down (h : T.Dec U J) (s : S.Sub T) : S.Dec U J :=
  fun i m R r => (h i m R (r.trans s)).trans (h i m S s).symm

theorem Dec.restrict (h : T.Dec U J) (a : ∀ x, K x → J x) : T.Dec U K :=
  fun i m => h i (a i m)

theorem Block.up (h : T.Block U J) (a : ∀ x, J x → K x) : T.Block U K :=
  fun S s g => h S s (g.restrict a)

theorem New.down (h : T.New U) (s : S.Sub T) : S.New U :=
  fun R r => h R (r.trans s)

theoremₛ fix_yes_l (h : (U i).mem T) : T.Fix U i ((U i).mem T) :=
  fun _ s => iff_of_true ((U i).lower s h) h

/-- 若没有整体决定，任意旧答案都能在某个位上被反驳。 -/
theoremₛ New.diff_l (h : T.New U) (b : X → Prop) (S : Tree I) (s : S.Sub T) :
    ∃ R : Tree I, R.Sub S ∧ ∃ i, R.Fix U i (¬b i) := by
  apply Classical.byContradiction
  intro bad
  apply h S s
  intro i _
  by_cases bi : b i
  · apply fix_yes_l
    apply (U i).regular
    intro R r n
    exact bad ⟨R, r, i, fun A a => iff_of_false (n A a) (fun nb => nb bi)⟩
  · have no (R : Tree I) (r : R.Sub S) : ¬(U i).mem R := by
      intro m
      exact bad ⟨R, r, i, fun A a => iff_of_true ((U i).lower a m) bi⟩
    exact fun R r => iff_of_false (no R r) (no S (.refl S))

/-- 把“可再加强以找到一个反例坐标”局部化到可数个坐标。
只在结论中对纯加强量化，下方找到的反例允许延长树干。 -/
theoremₛ localize_l (T : Tree I) (P : Tree I → X → Prop)
    (lower : ∀ S R : Tree I, R.Sub S → ∀ i, P S i → P R i)
    (dense : ∀ S : Tree I, S.Sub T → ∃ R : Tree I, R.Sub S ∧ ∃ i, P R i) :
    ∃ Q : Tree I, Q.Pure T ∧ ∃ J, Small J ∧
      ∀ S : Tree I, S.Pure Q → ∃ R : Tree I, R.Sub S ∧ ∃ i, J i ∧ P R i := by
  classical
  let hit (Q : Tree I) (J : X → Prop) :=
    ∀ S : Tree I, S.Pure Q → ∃ R : Tree I, R.Sub S ∧ ∃ i, J i ∧ P R i
  let good (t : Node) := ∃ Q : Tree I, Q.Sub T ∧ Q.stem = t ∧ ∃ J, Small J ∧ hit Q J
  have step (t : Node) (m : T.mem t)
      (pos : I.Pos (fun k => T.mem (t ++ [k]) ∧ good (t ++ [k]))) : good t := by
    let A := fun k => T.mem (t ++ [k]) ∧ good (t ++ [k])
    have ex (k) (a : A k) : ∃ Q : Tree I, Q.Sub T ∧ Q.stem = t ++ [k] ∧
        ∃ J, Small J ∧ hit Q J := a.2
    obtain ⟨F, f⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (ex k)
    obtain ⟨J, cj, hj⟩ := Small.collect_l (A := A) (F := fun k a => hit (F k a))
      (fun k a => (f k a).2.2) (by
        intro k a L K e l S s
        obtain ⟨R, r, i, v, p⟩ := l S s
        exact ⟨R, r, i, e i v, p⟩)
    obtain ⟨Q, q, _, back⟩ := paste_l (T := T.cut m) pos F
      (fun k a => sub_cut_l (f k a).1 m (by rw [(f k a).2.1]; exact List.prefix_append _ _))
      (fun k a => (f k a).2.1)
    refine ⟨Q, q.1.trans (cut_sub_l m), q.2, J, cj, ?_⟩
    intro S s
    obtain ⟨k, mk, _⟩ := (S.split S.root).other 0
    have sk : S.mem (t ++ [k]) := (s.2.trans q.2 : S.stem = t) ▸ mk
    obtain ⟨a, g⟩ := back k (s.1 sk)
    have ps : (S.cut sk).Pure (F k a) :=
      ⟨fun _ z => g _ (s.1 z.1) z.2, (f k a).2.1.symm⟩
    obtain ⟨R, r, h⟩ := hj k a _ ps
    exact ⟨R, r.trans (cut_sub_l sk), h⟩
  have root : good T.stem := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨Q, q, none⟩ := T.prune_l good step bad
    obtain ⟨S, s, i, m⟩ := dense Q q.1
    apply none S.stem (s S.root)
    exact ⟨S, s.trans q.1, rfl, _, Small.one_l i, fun R h => ⟨R, .refl _, i, rfl, lower S R h.1 i m⟩⟩
  obtain ⟨Q, q, e, h⟩ := root
  exact ⟨Q, ⟨q, e⟩, h⟩

end Tree
end YesMetaZFC.Model.Forcing.Laver
