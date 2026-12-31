import YesMetaZFC.Model.Forcing.Applications.Laver.Names
import YesMetaZFC.Model.Forcing.Applications.Laver.Tree

/-! # 泛型分支的布尔值名称

直接用树干第 n 位等于 m 的条件。没有到达第 n 位时，能选择另一后继，
所以正则化不会偷偷使短树干决定该位。
-/

namespace YesMetaZFC.Model.Forcing.Laver.Tree
variable {I : Ideal}

theoremₛ length_l (T : Tree I) (n : Nat) :
    ∃ S : Tree I, S.Sub T ∧ n ≤ S.stem.length := by
  induction n with
  | zero => exact ⟨T, .refl _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨S, s, l⟩ := ih
    obtain ⟨k, h, _⟩ := (S.split S.root).other 0
    exact ⟨S.cut h, (cut_sub_l h).trans s, by
      change n+1 ≤ (S.stem ++ [k]).length
      simpa using Nat.succ_le_succ l⟩

theoremₛ stem_down_l {T S : Tree I} {n m : Nat} (s : S.Sub T)
    (h : T.stem[n]? = some m) : S.stem[n]? = some m := by
  obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨t, e⟩ := s.stem
  rw [← e, List.getElem?_append_left l, h]

theoremₛ avoid_digit_l (T : Tree I) {n} (l : T.stem.length ≤ n) (m : Nat) :
    ∃ S : Tree I, S.Sub T ∧ ∃ k, S.stem[n]? = some k ∧ k ≠ m := by
  obtain ⟨S, s, a⟩ := T.length_l n
  let t := S.stem.take n
  have len : t.length = n := by simp [t, Nat.min_eq_left a]
  have e := List.take_prefix n S.stem
  have u : T.mem t := T.closed (s S.root) (prefix_le_l s.stem e (by rw [len]; exact l)) e
  obtain ⟨k, h, d⟩ := (T.split u).other m
  refine ⟨T.cut h, cut_sub_l h, k, ?_, d⟩
  change (t ++ [k])[n]? = _
  rw [List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self]
  rfl

def branch_l (I : Ideal) : (order_l I).Matrix_l Nat Nat := fun n m => {
  mem := fun T => T.stem[n]? = some m
  lower := fun h g => stem_down_l h g
  regular := by
    intro T reg
    have dense := ((order_l I).ro_reg_dense_iff_l _ T).mp reg
    rcases Nat.lt_or_ge n T.stem.length with l | l
    · obtain ⟨S, s, h⟩ := dense T (.refl _)
      have e := List.getElem?_eq_getElem l
      exact e.trans ((stem_down_l s e).symm.trans h)
    · obtain ⟨S, s, k, v, ne⟩ := avoid_digit_l T l m
      obtain ⟨R, r, w⟩ := dense S s
      exact False.elim (ne (Option.some.inj ((stem_down_l r v).symm.trans w)))
}

theoremₛ branch_fn_l (T : Tree I) : (order_l I).Function_l (branch_l I) T := by
  constructor
  · intro i S _
    obtain ⟨R, r, h⟩ := S.length_l (i+1)
    exact ⟨R, r, _, List.getElem?_eq_getElem (Nat.lt_of_succ_le h)⟩
  · intro S _ i y z a b
    change S.stem[i]? = some y at a
    exact Option.some.inj (a.symm.trans b)

theoremₛ branch_fresh_l (I : Ideal) : (order_l I).AddsFresh_l Nat.lt Nat := by
  refine ⟨branch_l I, full_l I, branch_fn_l _, ((order_l I).fresh_iff_l _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro n
    apply ((order_l I).old_iff_l _ _ _).mpr
    intro S _
    obtain ⟨R, r, h⟩ := S.length_l n
    exact ⟨R, r, fun i l => ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le l h)⟩⟩
  · intro S _ d
    obtain ⟨k, m⟩ := d S.stem.length trivial
    change S.stem[S.stem.length]? = some k at m
    rw [List.getElem?_eq_none (Nat.le_refl _)] at m
    contradiction

end YesMetaZFC.Model.Forcing.Laver.Tree
