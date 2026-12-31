import YesMetaZFC.Model.SetTheory.Supertasks.UrnPaste
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 一条日程在不同子序列上逼近任意预定的可数多列目标

对目标日程直接数不同的操作数，比指定一个编号区间计数更强。
所有逼近在同一条合法日程上完成，且精确保留每只球的最终去留。
-/
namespace YesMetaZFC.SetTheory.Supertasks
open Classical YesMetaZFC.Logic.Arithmetic.NatPairing

/-- 对任意允许点和任意长度的已有记录，找到一个延长，使整段邻域
都满足指定要求。小条件可以在下一轮重新写入新的有限要求。 -/
defₛ DenseTest_l (G P : Plan → Prop) : Prop :=
  ∀ x, G x → ∀ m, ∃ y, G y ∧ Agree_l m y x ∧ ∃ b, ∀ z, Agree_l b z y → P z

/-- 返回一个落在 G 的闭包中并满足所有要求的对象。G 自身不必闭。 -/
theoremₛ dense_meet_l {G : Plan → Prop} {P : Nat → Plan → Prop} (dense : ∀ i, DenseTest_l G (P i))
    {x} (start : G x) (m : Nat) :
    ∃ y, Agree_l m y x ∧ (∀ i, ∃ t, G t ∧ Agree_l i t y) ∧ ∀ i, P i y := by
  let S := {t : Plan × Nat // G t.1}
  let a : S := ⟨(x,m),start⟩
  have advance i (p : S) : ∃ q : S,
      p.val.2 < q.val.2 ∧ Agree_l p.val.2 q.val.1 p.val.1 ∧
        ∀ z, Agree_l q.val.2 z q.val.1 → P i z := by
    obtain ⟨y,t,e,b,hit⟩ := dense i _ p.property p.val.2
    exact ⟨⟨(y,p.val.2+b+1),t⟩,by dsimp; omega,e,fun z h => hit _ (fun j l => h j (by dsimp; omega))⟩
  obtain ⟨next,rule⟩ := Classical.axiomOfChoice fun n => Classical.axiomOfChoice (advance n)
  let T : Nat → S := Nat.rec a next
  let k n := (T n).val.2
  let t n := (T n).val.1
  have step n : k n < k (n+1) := (rule n (T n)).1
  have high n : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i)
  have linked {i j} (l : i ≤ j) (u : Nat) (s : u < k i) :
      u < k j ∧ t j u = t i u := by
    induction l with
    | refl => exact ⟨s,rfl⟩
    | @step j le ih =>
      exact ⟨Nat.lt_trans ih.1 (step _),((rule j (T j)).2.1 u ih.1).trans ih.2⟩
  let y i := t (i+1) i
  have agree i : Agree_l (k i) y (t i) := by
    intro j l
    rcases Nat.le_total i (j+1) with a | a
    · exact (linked a _ l).2
    · exact (linked a j (high _)).2.symm
  refine ⟨y,agree 0,fun i => ⟨t i,(T i).property,fun j l =>
    (agree i j (Nat.lt_of_lt_of_le l (high i))).symm⟩,?_⟩
  exact fun i => (rule i (T i)).2.2 y (agree (i+1))

namespace Urn
variable {K : Nat} {S : Nat → Prop} {r : Plan}

theoremₛ Realizes_l.settle_l (h : Realizes_l K S r) (i : Nat) :
    ∃ k, ∀ z, Agree_l k z r → Left_l z i → S i := by
  by_cases v : S i
  · exact ⟨0,fun _ _ _ => v⟩
  have hit : ∃ j, r j = i := Classical.byContradiction fun no =>
    v ((iff_of_eq (congrFun h.2 i)).mp (fun j e => no ⟨j,e⟩))
  obtain ⟨j,e⟩ := hit
  exact ⟨j+1,fun z a t => (t _ ((a _ (Nat.lt_succ_self j)).trans e)).elim⟩

/-- 每一项要求尚可插入一项永久球的判定，因此同一指定终态的日程空间有
可数稠密开交性质。 -/
theoremₛ meet_schedule_l {P : Nat → Plan → Prop} (h : Realizes_l K S r)
    (dense : ∀ j, DenseTest_l (Realizes_l K S) (P j)) (m : Nat) :
    ∃ t, Realizes_l K S t ∧ Agree_l m t r ∧ ∀ i, P i t := by
  let Q i t := P i t ∧ (Left_l t i → S i)
  have more i : DenseTest_l (Realizes_l K S) (Q i) := by
    intro x p l
    obtain ⟨y,ok,e,b,hit⟩ := dense i x p l
    obtain ⟨k,settle⟩ := ok.settle_l i
    exact ⟨y,ok,e,b+k,fun z a =>
      ⟨hit z (fun j v => a j (by omega)),settle z (fun j v => a j (by omega))⟩⟩
  obtain ⟨t,ag,close,w⟩ := dense_meet_l more h m
  refine ⟨t,⟨⟨?_,?_⟩,?_⟩,ag,fun i => (w i).1⟩
  · intro i j e
    obtain ⟨x,v,a⟩ := close (i+j+1)
    exact v.1.1 ((a i (by omega)).trans (e.trans (a j (by omega)).symm))
  · intro i
    obtain ⟨x,v,a⟩ := close (i+1)
    exact a _ (Nat.lt_succ_self i) ▸ v.1.2 i
  · refine funext fun i => propext ⟨(w i).2,fun p j e => ?_⟩
    obtain ⟨y,v,a⟩ := close (j+1)
    exact ((iff_of_eq (congrFun v.2 i)).mpr p) _ ((a _ (Nat.lt_succ_self _)).trans e)

theoremₛ mismatch_eq_l {f g : Plan} {n} (a : Agree_l n f g) (z : Plan) :
    mismatches_l f z n = mismatches_l g z n := by
  apply Nat.le_antisymm
  · exact tally_mono_l fun i l p e => p ((a i l).trans e)
  · exact tally_mono_l fun i l p e => p ((a i l).symm.trans e)

defₛ Imitates_l (r : Plan) (L : Nat → Nat) (g : Nat → Plan) : Prop :=
  ∀ p b : Nat, ∃ n, b ≤ n ∧ b ≤ L n ∧ p * mismatches_l r (g n) (L n) ≤ L n

/-- 对可数个任意变动的目标序列，只要快照长度无界，一条实际日程就能
在各自的子序列上以趋零的相对误差复现它们。可先指定任意合法前缀。 -/
theoremₛ universal_l (h : Realizes_l K S r) (m : Nat) (L : Nat → Nat → Nat)
    (big : ∀ i b, ∃ n, b ≤ n ∧ b ≤ L i n)
    (g : Nat → Nat → Plan) (target : ∀ i j, Realizes_l K S (g i j)) :
    ∃ y, Realizes_l K S y ∧ Agree_l m y r ∧ ∀ i, Imitates_l y (L i) (g i) := by
  let Q (i j : Nat) (t : Plan) :=
    ∃ n, j ≤ n ∧ j ≤ L i n ∧ j*mismatches_l t (g i n) (L i n) ≤ L i n
  have dense (j : Nat) : DenseTest_l (Realizes_l K S) (Q (unpair_l j).1 j) := by
    intro x p l
    let i := (unpair_l j).1
    obtain ⟨n,k,b⟩ := big i (j+j*(2*l))
    obtain ⟨y,ok,old,cost,_⟩ := paste_l p (target i n) l
    refine ⟨y,ok,old,L i n,fun z e => ⟨n,by omega,by change j ≤ L i n; omega,?_⟩⟩
    rw [mismatch_eq_l e]
    exact Nat.le_trans (Nat.mul_le_mul_left j (cost _)) (Nat.le_trans (Nat.le_add_left _ _) b)
  obtain ⟨y,v,e,p⟩ := meet_schedule_l h dense m
  refine ⟨y,v,e,fun i a b => ?_⟩
  let j := pair_l i (a+b)
  have l : a+b ≤ j := (pair_le _ _).2
  have q : Q i j y := by simpa only [j,unpair_pair_l] using p j
  obtain ⟨n,t,k,z⟩ := q
  exact ⟨n,by omega,by omega,Nat.le_trans (Nat.mul_le_mul_right _ (by omega : a ≤ j)) z⟩

end Urn

end YesMetaZFC.SetTheory.Supertasks
