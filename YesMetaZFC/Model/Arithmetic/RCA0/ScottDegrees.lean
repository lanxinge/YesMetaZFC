import YesMetaZFC.Model.Arithmetic.RCA0.SeparationPath
import YesMetaZFC.Logic.Arithmetic.Recursive.RelativeSeparation

/-! # Scott 集的图灵度与一次跳跃的路径上界

每个 oracle 有自身无法分离的可枚举对，因此 Scott 集总能严格提高给定的图灵度。
反向，判定原树左子树的有限失效证书只需原 oracle 的一次跳跃。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing
open Logic.Arithmetic.PrimitiveRecursive Logic.Arithmetic.BinaryWord PA.Scott DeadBranches
set_option autoImplicit false

noncomputable def Cone_d (X Y : Nat → Bool) : Prop := Rec_d X (bit_l Y)

theorem cone_ideal_m (X : Nat → Bool) : Ideal_d (Cone_d X) where
  inhabited_m := ⟨X, Prim.bit.rec_m⟩
  join_m _ _ h k := Rec_d.join_m h k
  down_m _ _ h k := Rec_d.trans_m k h

theorem scott_above_m {F : (Nat → Bool) → Prop} (hS : Scott_d F) {X : Nat → Bool} (hx : F X) :
    ∃ Y, F Y ∧ Rec_d Y (bit_l X) ∧ ¬ Rec_d X (bit_l Y) := by
  obtain_dep ⟨A, B, ha, hb, disj, no⟩ := inseparable_m X
  obtain_dep ⟨D, hd, yes, neg⟩ := SeparatorTree.separates_m hS X hx A B ha hb disj
  refine ⟨join_l X D, hS.join_m _ _ hx hd, (Prim.join_left_m _ _).rec_m, fun red => ?_⟩
  exact no D ((Prim.join_right_m _ _).rec_m.trans_m red) yes neg

theorem cone_not_wkl_m (X : Nat → Bool) : ¬ Theory.Models (ideal_l (cone_ideal_m X)) Logic.Arithmetic.WKL0.theory_m := by
  intro h
  obtain_dep ⟨Y, le, _, no⟩ := scott_above_m ((scott_wkl_iff_m (cone_ideal_m X)).mpr h) (X := X) Prim.bit.rec_m
  exact no le

/-- 对堆码树，路径的特征函数可由给定跳跃实数计算。 -/
theorem path_below_jump_m {X J T : Nat → Bool} (jump : ∀ i, Jump.jump_d X i ↔ J i = true)
    (red : Rec_d X (bit_l T)) (tree : parent_d T) (root : ∀ k, level_d T 1 k) :
    ∃ f, Rec_d J (bit_l f) ∧ ∀ n, T (word_l f n)=true := by
  obtain ⟨e, he⟩ := Jump.complete_m ((prefer_ce_m T true).transport_m red)
  let D (a : Nat) := J (pair_l e a)
  have eq (a : Nat) : prefer_d T true a ↔ D a=true := (he a).trans (jump _)
  obtain_dep ⟨f, hf, path⟩ := SeparationPath.follow_m (D := D) root (fun a => (eq a).mp) (fun a h => by
    cases b : D a with
    | false => rfl
    | true => exact (prefer_disjoint_m tree a ((eq a).mpr b) h).elim)
  exact ⟨f, hf.trans_m (Prim.bit.comp (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).rec_m, path⟩

theorem scott_path_below_jump_m {X J T : Nat → Bool} (jump : ∀ i, Jump.jump_d X i ↔ J i=true)
    (red : Rec_d X (bit_l T)) (pref : ∀ l, T (bits_code_l l)=true → ∀ k, T (bits_code_l (l.take k))=true)
    (inf : ∀ n, ∃ l : List Bool, l.length=n ∧ T (bits_code_l l)=true) :
    ∃ f, Rec_d J (bit_l f) ∧ ∀ n, T (bits_code_l (path_l f n))=true := by
  obtain ⟨tree, root⟩ := SeparationPath.heap_tree_m pref inf
  obtain_dep ⟨f, hf, e⟩ := path_below_jump_m jump ((query_m T ScottCoding.packed_rec_m).trans_m red) tree root
  exact ⟨f, hf, fun n => by simpa only [ScottCoding.packed_word_m] using e n⟩

end YesMetaZFC.Model.Arithmetic.RCA0
