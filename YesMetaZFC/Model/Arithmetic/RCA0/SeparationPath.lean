import YesMetaZFC.Model.Arithmetic.RCA0.DeadBranches
import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification

/-! # 从可枚举分离到二叉树的无限路径

在每个节点同时比较两个子树的有限层。分离集选择可继续伸展的一侧，
沿其查询作原始递归便得到实数族中的方向序列。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.BinaryWord
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive PA.Scott DeadBranches
set_option autoImplicit false

namespace SeparationPath

private noncomputable def follow_l (D : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n+1 => let a := follow_l D n; child_l a (D a)

private theorem follow_prim_m (D : Nat → Bool) : Prim D (follow_l D) := by
  let s (z : Nat) := snd_l (snd_l z)
  let step (z : Nat) := s z+s z+bit_l D (s z)
  have hs : primitive_l s := primitive_l.snd_m .right
  have hg := (Prim.pure (X := D) (primitive_l.add_m .left .right)).comp
    ((Prim.pure (hs.add_m hs)).pair (Prim.bit.comp (.pure hs)))
  simp only [fst_pair_l, snd_pair_l] at hg
  have e (a n : Nat) : run_l (fun _ => 1) step a n = follow_l D n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [run_l, step, s, snd_pair_l, ih, follow_l, child_l]
      cases h : D (follow_l D n) <;> simp [bit_l, h]
  have run := (Prim.prec (.pure (primitive_l.const_m 1)) (show Prim D step from hg)).comp
    (.pure (.pair .zero primitive_l.id_m))
  simpa only [fst_pair_l, snd_pair_l, e] using run

private theorem follow_word_m (D : Nat → Bool) (n : Nat) :
    follow_l D n = word_l (fun i => D (follow_l D i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_l, ←ih]; rfl

theorem follow_m {T D : Nat → Bool} (root : ∀ k, level_d T 1 k)
    (goR : ∀ a, prefer_d T true a → D a=true) (goL : ∀ a, prefer_d T false a → D a=false) :
    ∃ f, Rec_d D (bit_l f) ∧ ∀ n, T (word_l f n) = true := by
  have live (n : Nat) : 0 < follow_l D n ∧ ∀ k, level_d T (follow_l D n) k := by
    induction n with
    | zero => exact ⟨Nat.zero_lt_one, root⟩
    | succ n ih =>
      let a := follow_l D n
      have ha : 0<a := ih.1
      refine ⟨by change 0<a+a+(D a).toNat; omega, ?_⟩
      intro k
      change level_d T (child_l a (D a)) k
      have next := (level_step_m T a k).mp (ih.2 (k+1))
      cases hb : D a with
      | false =>
        by_cases hl : level_d T (child_l a false) k
        · exact hl
        · have e := goR a ⟨k, ha, hl, next.resolve_left hl⟩
          simp [hb] at e
      | true =>
        by_cases hr : level_d T (child_l a true) k
        · exact hr
        · have e := goL a ⟨k, ha, hr, next.resolve_right hr⟩
          simp [hb] at e
  refine ⟨fun i => D (follow_l D i), (Prim.bit.comp (follow_prim_m D)).rec_m, ?_⟩
  intro n
  obtain_dep ⟨t, ht, h⟩ := (live n).2 0
  have hz : t=0 := by change t<1 at ht; omega
  rw [←follow_word_m D n]
  simpa only [hz, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using h

theorem branch_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (sep : Separates_d F)
    {T : Nat → Bool} (ht : F T) (tree : parent_d T) (root : ∀ k, level_d T 1 k) :
    ∃ f, F f ∧ ∀ n, T (word_l f n) = true := by
  obtain_dep ⟨D, hd, goR, goL⟩ := sep T ht _ _ (prefer_ce_m T true) (prefer_ce_m T false) (prefer_disjoint_m tree)
  obtain_dep ⟨f, hf, path⟩ := follow_m root goR goL
  exact ⟨f, hI.down_m D f hd hf, path⟩

theorem heap_tree_m {X : Nat → Bool} (pref : ∀ l, X (bits_code_l l)=true → ∀ k, X (bits_code_l (l.take k))=true)
    (inf : ∀ n, ∃ l : List Bool, l.length=n ∧ X (bits_code_l l)=true) :
    parent_d (fun a => X (ScottCoding.packed_l a)) ∧ ∀ n, level_d (fun a => X (ScottCoding.packed_l a)) 1 n := by
  let T (a : Nat) := X (ScottCoding.packed_l a)
  have tree : parent_d T := by
    intro y hy hyT
    obtain ⟨f, n, rfl⟩ := exists_word_m y (by omega)
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl 1) hy)
    | succ n =>
      have h := pref (path_l f (n+1)) (by simpa only [T, ScottCoding.packed_word_m] using hyT) n
      rw [path_take f (Nat.le_succ _)] at h
      have b : (f n).toNat ≤ 1 := by cases f n <;> decide
      have e : word_l f (n+1)/2 = word_l f n := by rw [word_l]; omega
      simpa only [T, e, ScottCoding.packed_word_m] using h
  have root (n : Nat) : level_d T 1 n := by
    obtain_dep ⟨l, hl, h⟩ := inf n
    obtain ⟨f, ef⟩ := ScottCoding.list_path_m l
    rw [hl] at ef
    rw [ef] at h
    obtain ⟨lo, hi⟩ := word_bounds_m f n
    rw [Nat.pow_succ] at hi
    refine ⟨word_l f n-2^n, by omega, ?_⟩
    rw [Nat.one_mul, show 2^n+(word_l f n-2^n) = word_l f n by omega]
    simpa only [T, ScottCoding.packed_word_m] using h
  exact ⟨tree, root⟩

theorem scott_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (sep : Separates_d F) : Scott_d F := by
  refine ⟨hI, ?_⟩
  intro X hx pref inf
  let T (a : Nat) := X (ScottCoding.packed_l a)
  have ht : F T := hI.down_m X T hx (query_m X ScottCoding.packed_rec_m)
  obtain ⟨tree, root⟩ := heap_tree_m pref inf
  obtain_dep ⟨f, hf, path⟩ := branch_m hI sep ht tree root
  exact ⟨f, hf, fun n => by simpa only [T, ScottCoding.packed_word_m] using path n⟩

end SeparationPath

theorem omega_wkl_separation_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) :
    Theory.Models (ideal_l hI) Logic.Arithmetic.WKL0.theory_m ↔ Separates_d F :=
  (scott_wkl_iff_m hI).symm.trans ⟨SeparatorTree.separates_m, SeparationPath.scott_m hI⟩

end YesMetaZFC.Model.Arithmetic.RCA0
