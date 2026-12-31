import YesMetaZFC.Model.Forcing.Order.Tree
import Lean.Elab.Tactic.Omega

/-! # 理想 Laver 力迫

以树干以上的锥表示条件。补上树干的所有真前缀即通常的前缀树。
每个存活节点必须立刻分裂，不能在后继子树中跳过一层。
-/

namespace YesMetaZFC.Model.Forcing.Laver

/-- ω 上含所有单点的真理想。有限并给出任意有限集的小性。 -/
structure Ideal where
  small : (Nat → Prop) → Prop
  mono : ∀ {A B}, (∀ n, A n → B n) → small B → small A
  join : ∀ {A B}, small A → small B → small (fun n => A n ∨ B n)
  single : ∀ k, small (fun n => n = k)
  proper : ¬small (fun _ => True)

namespace Ideal
variable (I : Ideal)

def Pos (A : Nat → Prop) : Prop := ¬I.small A

theorem Pos.up {I : Ideal} {A B : Nat → Prop} (h : I.Pos A)
    (e : ∀ n, A n → B n) : I.Pos B :=
  fun hb => h (I.mono e hb)

theorem Pos.other {I : Ideal} {A} (h : I.Pos A) (k : Nat) : ∃ n, A n ∧ n ≠ k := by
  apply Classical.byContradiction
  intro bad
  exact h (I.mono (fun n hn => Classical.byContradiction fun ne => bad ⟨n, hn, ne⟩)
    (I.single k))

theoremₛ trim_l {A B : Nat → Prop} (h : I.Pos A) (b : I.small B) :
    I.Pos (fun n => A n ∧ ¬B n) := by
  intro c
  apply h
  apply I.mono _ (I.join c b)
  intro n hn
  exact (Classical.em (B n)).elim Or.inr fun e => Or.inl ⟨hn, e⟩

end Ideal

abbrev Node := List Nat

theoremₛ prefix_le_l {u v w : Node} (hu : u <+: w) (hv : v <+: w)
    (le : u.length ≤ v.length) : u <+: v :=
  (List.prefix_or_prefix_of_prefix hu hv).elim id fun h =>
    (h.eq_of_length_le le).symm ▸ List.prefix_refl _

theoremₛ first_l {u v : Node} (h : u <+: v) (ne : v ≠ u) :
    ∃ k, (u ++ [k]) <+: v := by
  obtain ⟨z, rfl⟩ := h
  cases z with
  | nil => exact False.elim (ne (List.append_nil _))
  | cons k z => exact ⟨k, z, by simp⟩

theoremₛ child_unique_l {s t : Node} {k l : Nat}
    (h : s ++ [k] <+: t) (g : s ++ [l] <+: t) : k = l := by
  have e := (prefix_le_l h g (by simp)).eq_of_length_le (by simp)
  exact List.cons.inj (List.append_cancel_left e) |>.1

/-- 树干本身也须正分裂，`mem` 仅保留延伸树干的节点。 -/
structure Tree (I : Ideal) where
  stem : Node
  mem : Node → Prop
  root : mem stem
  above : ∀ {s}, mem s → stem <+: s
  closed : ∀ {s t}, mem t → stem <+: s → s <+: t → mem s
  split : ∀ {s}, mem s → I.Pos (fun k => mem (s ++ [k]))

variable {I : Ideal}

namespace Tree

def Sub (S T : Tree I) : Prop := ∀ ⦃s⦄, S.mem s → T.mem s
def Pure (S T : Tree I) : Prop := S.Sub T ∧ S.stem = T.stem

variable {R S T : Tree I}
theorem Sub.refl (T : Tree I) : T.Sub T := fun _ h => h
theorem Sub.trans (h : R.Sub S) (g : S.Sub T) : R.Sub T := fun _ a => g (h a)
theorem Sub.stem (h : S.Sub T) : T.stem <+: S.stem := T.above (h S.root)
theorem Pure.refl (T : Tree I) : T.Pure T := ⟨.refl _, rfl⟩
theorem Pure.trans (h : R.Pure S) (g : S.Pure T) : R.Pure T :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

def order_l (I : Ideal) : PO_pre (Tree I) where
  le := Sub
  le_refl := Sub.refl
  le_trans h g := Sub.trans h g

def full_l (I : Ideal) : Tree I where
  stem := []
  mem _ := True
  root := trivial
  above := fun {_} _ => List.nil_prefix
  closed := fun {_ _} _ _ _ => trivial
  split := fun {_} _ => I.proper

def cut (T : Tree I) {s : Node} (h : T.mem s) : Tree I where
  stem := s
  mem t := T.mem t ∧ s <+: t
  root := ⟨h, List.prefix_refl _⟩
  above := fun m => m.2
  closed m g k := ⟨T.closed m.1 ((T.above h).trans g) k, g⟩
  split m := (T.split m.1).up fun _ hk => ⟨hk, m.2.trans (List.prefix_append _ _)⟩

theoremₛ cut_sub_l {s} (h : T.mem s) : (T.cut h).Sub T := fun _ g => g.1

theoremₛ sub_cut_l (h : R.Sub T) {s} (m : T.mem s) (e : s <+: R.stem) :
    R.Sub (T.cut m) := fun _ a => ⟨h a, e.trans (R.above a)⟩

theoremₛ cut_pure_l (h : S.Sub T) {s} (m : S.mem s) (n : T.mem s) :
    (S.cut m).Pure (T.cut n) :=
  ⟨fun _ a => ⟨h a.1, a.2⟩, rfl⟩

abbrev Kids (T : Tree I) (k : Nat) := T.mem (T.stem ++ [k])

/-- 只在指定的正后继集上拼树。各后继必须是对应子树的树干。 -/
theoremₛ paste_l {A : Nat → Prop} (pos : I.Pos A) (F : ∀ k, A k → Tree I)
    (sub : ∀ k h, (F k h).Sub T) (stem : ∀ k h, (F k h).stem = T.stem ++ [k]) :
    ∃ Q : Tree I, Q.Pure T ∧ (∀ k h, (F k h).Sub Q) ∧
      ∀ k, Q.mem (T.stem ++ [k]) → ∃ h : A k,
        ∀ t, Q.mem t → T.stem ++ [k] <+: t → (F k h).mem t := by
  let M := fun t => t = T.stem ∨ ∃ k, ∃ h : A k, (F k h).mem t
  have under : ∀ {t}, M t → T.mem t := by
    rintro t (rfl | ⟨k, h, m⟩)
    · exact T.root
    · exact sub k h m
  have above {k} {h : A k} {t} (m : (F k h).mem t) : T.stem ++ [k] <+: t :=
    (stem k h) ▸ (F k h).above m
  have back {k t} (m : M t) (e : T.stem ++ [k] <+: t) : ∃ h : A k, (F k h).mem t := by
    rcases m with rfl | ⟨l, h, n⟩
    · have := e.length_le
      simp at this
      omega
    · obtain rfl := child_unique_l e (above n)
      exact ⟨h, n⟩
  have split : ∀ {t}, M t → I.Pos (fun k => M (t ++ [k])) := by
    rintro t (rfl | ⟨k, h, m⟩)
    · exact pos.up fun k h => Or.inr ⟨k, h, stem k h ▸ (F k h).root⟩
    · exact ((F k h).split m).up fun _ a => Or.inr ⟨k, h, a⟩
  have closed : ∀ {s t}, M t → T.stem <+: s → s <+: t → M s := by
    intro s t m a b
    by_cases e : s = T.stem
    · exact Or.inl e
    obtain ⟨k, g⟩ := first_l a e
    obtain ⟨h, n⟩ := back m (g.trans b)
    exact Or.inr ⟨k, h, (F k h).closed n (by rw [stem]; exact g) b⟩
  let Q : Tree I := ⟨T.stem, M, Or.inl rfl, fun m => T.above (under m), closed, split⟩
  refine ⟨Q, ⟨fun _ m => under m, rfl⟩, fun k h _ m => Or.inr ⟨k, h, m⟩, ?_⟩
  intro k m
  obtain ⟨h, _⟩ := back m (List.prefix_refl _)
  exact ⟨h, fun _ n e => (back n e).choose_spec⟩

/-- 若好后继集为正即可推回父节点，则坏树干可修剪成全坏的树。 -/
theoremₛ prune_l (T : Tree I) (good : Node → Prop)
    (step : ∀ t, T.mem t → I.Pos (fun k => T.mem (t ++ [k]) ∧ good (t ++ [k])) → good t)
    (bad : ¬good T.stem) : ∃ Q : Tree I, Q.Pure T ∧ ∀ t, Q.mem t → ¬good t := by
  let M := fun t => T.mem t ∧ ∀ u, T.stem <+: u → u <+: t → ¬good u
  have root : M T.stem :=
    ⟨T.root, fun u h g => (h.eq_of_length_le g.length_le) ▸ bad⟩
  have split : ∀ {t}, M t → I.Pos (fun k => M (t ++ [k])) := by
    intro t m
    have b := m.2 t (T.above m.1) (List.prefix_refl _)
    have sm := Classical.byContradiction fun h => b (step t m.1 h)
    apply (I.trim_l (T.split m.1) sm).up
    intro k a
    refine ⟨a.1, ?_⟩
    intro u e g
    by_cases l : u.length ≤ t.length
    · exact m.2 u e (prefix_le_l g (List.prefix_append t [k]) l)
    · have eq := g.eq_of_length_le (by simp; omega)
      subst u
      exact fun h => a.2 ⟨a.1, h⟩
  let Q : Tree I := ⟨T.stem, M, root, fun m => T.above m.1,
    fun m a b => ⟨T.closed m.1 a b, fun u g h => m.2 u g (h.trans b)⟩, split⟩
  exact ⟨Q, ⟨fun _ m => m.1, rfl⟩, fun t m => m.2 t (T.above m.1) (List.prefix_refl _)⟩

end Tree
end YesMetaZFC.Model.Forcing.Laver
