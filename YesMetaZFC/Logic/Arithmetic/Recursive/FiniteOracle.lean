import YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
import YesMetaZFC.Tactic.ObtainDep

/-! # 相对原始递归计算的有限 oracle 读取

一个表由长度和已知应答组成。超出表长的查询返回零表示未完成，成功结果以
后继编码。对每个输入，所有与 oracle 相符的成功应答都正确，充分长的表总能成功。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle.Finite
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def Match_d (X : Nat → Bool) (w : Nat) : Prop :=
  ∀ i < fst_l w, entry_l (snd_l w) i = bit_l X i

theorem match_pack_m (X : Nat → Bool) (k : Nat) : Match_d X (pair_l k (pack_l (bit_l X) k)) := by
  simp only [Match_d, fst_pair_l, snd_pair_l]
  exact fun i hi => entry_pack_l _ hi

noncomputable def Answer_d (X : Nat → Bool) (v : Nat → Nat) (y : Nat) : Prop :=
  (∀ w, Match_d X w → v w = 0 ∨ v w = y+1) ∧
  ∃ k, ∀ w, k ≤ fst_l w → Match_d X w → v w = y+1

private noncomputable def bind_l (n : Nat) (f : Nat → Nat) : Nat := if n=0 then 0 else f (n-1)

private theorem bind_prim_m {u : Nat → Nat} {v : Nat → Nat → Nat} (hu : primitive_l u)
    (hv : primitive_l (fun z => v z (u z-1))) : primitive_l (fun z => bind_l (u z) (v z)) := by
  have h := (hu.zero_test_m.zero_test_m).mul_m hv
  have e (z : Nat) : (if (if u z=0 then 1 else 0)=0 then 1 else 0) * v z (u z-1) =
      bind_l (u z) (v z) := by by_cases h : u z=0 <;> simp [bind_l, h]
  simpa only [e] using h

private theorem pure_answer_m (X : Nat → Bool) (a : Nat) : Answer_d X (fun _ => a+1) a :=
  ⟨fun _ _ => Or.inr rfl, 0, fun _ _ _ => rfl⟩

private theorem bind_answer_m {X : Nat → Bool} {p : Nat → Nat} {q : Nat → Nat → Nat} {a b : Nat}
    (hp : Answer_d X p a) (hq : Answer_d X (fun w => q w a) b) :
    Answer_d X (fun w => bind_l (p w) (q w)) b := by
  constructor
  · intro w hw
    rcases hp.1 w hw with e | e
    · exact Or.inl (by simp [bind_l, e])
    · simpa [bind_l, e] using hq.1 w hw
  · obtain ⟨m, hm⟩ := hp.2
    obtain ⟨n, hn⟩ := hq.2
    exact ⟨max m n, fun w le hw => by simp [bind_l, hm w (Nat.le_trans (Nat.le_max_left _ _) le) hw,
      hn w (Nat.le_trans (Nat.le_max_right _ _) le) hw]⟩

/-- 普通原始递归模拟器的输入依次装入应答表和原程序输入。 -/
theorem approx_m {X : Nat → Bool} {f : Nat → Nat} (hf : Prim X f) :
    ∃ p, primitive_l p ∧ ∀ x, Answer_d X (fun w => p (pair_l w x)) (f x) := by
  induction hf with
  | @pure f h =>
    refine ⟨_, (h.comp primitive_l.right).next_m, fun x => ?_⟩
    simpa only [snd_pair_l] using pure_answer_m X (f x)
  | bit =>
    let read (z : Nat) := if snd_l z < fst_l (fst_l z) then entry_l (snd_l (fst_l z)) (snd_l z)+1 else 0
    have hp := (primitive_l.lt_test_m .right (primitive_l.fst_m .left)).mul_m
      (primitive_l.entry_m (primitive_l.snd_m .left) .right).next_m
    have e (z : Nat) : (if snd_l z < fst_l (fst_l z) then 1 else 0) * (entry_l (snd_l (fst_l z)) (snd_l z)+1) =
        read z := by by_cases h : snd_l z < fst_l (fst_l z) <;> simp [read, h]
    refine ⟨read, (by simpa only [e] using hp), fun x => ?_⟩
    have hit (w : Nat) (h : x < fst_l w) (hw : Match_d X w) : read (pair_l w x) = bit_l X x+1 := by
      simp only [read, fst_pair_l, snd_pair_l, ite_eq_left h, hw x h]
    refine ⟨fun w hw => ?_, x+1, fun w hk hw => hit w hk hw⟩
    by_cases h : x < fst_l w
    · exact Or.inr (hit w h hw)
    · exact Or.inl (by simp [read, h])
  | @pair f g _ _ ih jh =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    let v (z : Nat) := bind_l (p z) (fun a => bind_l (q z) (fun b => pair_l a b+1))
    have hv : primitive_l v := bind_prim_m hp (bind_prim_m hq (hp.pred_m.pair hq.pred_m).next_m)
    exact ⟨v, hv, fun x => bind_answer_m (ep x) (bind_answer_m (eq x) (pure_answer_m X _))⟩
  | @comp f g _ _ ih jh =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    let v (z : Nat) := bind_l (q z) (fun i => p (pair_l (fst_l z) i))
    have hv : primitive_l v := bind_prim_m hq (hp.comp (.pair .left hq.pred_m))
    refine ⟨v, hv, fun x => ?_⟩
    simpa only [v, fst_pair_l] using bind_answer_m (eq x) (ep (g x))
  | @prec f g _ _ ih jh =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    let step (z : Nat) := bind_l (snd_l (snd_l z)) (fun v =>
      q (pair_l (fst_l (fst_l z)) (pair_l (snd_l (fst_l z)) (pair_l (fst_l (snd_l z)) v))))
    have last := primitive_l.snd_m primitive_l.right
    have hs : primitive_l step := bind_prim_m last (hq.comp (.pair (primitive_l.fst_m .left)
      (.pair (primitive_l.snd_m .left) (.pair (primitive_l.fst_m .right) last.pred_m))))
    have e (a n : Nat) : Answer_d X (fun w => run_l p step (pair_l w a) n) (run_l f g a n) := by
      induction n with
      | zero => exact ep a
      | succ n ih =>
        simp only [run_l, step, fst_pair_l, snd_pair_l]
        exact bind_answer_m ih (eq _)
    refine ⟨_, primitive_l.fold_m hp hs (.pair .left (primitive_l.fst_m .right)) (primitive_l.snd_m .right), fun x => ?_⟩
    simpa only [fst_pair_l, snd_pair_l] using e (fst_l x) (snd_l x)

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle.Finite
