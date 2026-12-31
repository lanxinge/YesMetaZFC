import YesMetaZFC.Model.SetTheory.Supertasks.Urn
import YesMetaZFC.Model.SetTheory.Multiverse.PairIdeal

/-! # 每两个取球动作只允许交换次序

所有标准球最终离开，偶数步的罐内集合完全相同。奇数步在一对球中
保留的一个编号就是双列夹子。取球日程是外部的，不预设模型含有它的代码。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Multiverse Multiverse.SparseTrace Internal InnerModel
universe u

/-- 第 2i 次取走未选中的球，第 2i+1 次再取走选中的球。 -/
noncomputable def swap_l (c : Nat → Prop) (n : Nat) : Nat :=
  if n % 2 = 0 then pick_l (fun i => ¬ c i) (n/2) else pick_l c (n/2)

theoremₛ swap_even_l (c : Nat → Prop) (i : Nat) :
    swap_l c (2*i) = pick_l (fun j => ¬ c j) i := by
  simp only [swap_l,show 2*i % 2 = 0 by omega,ite_true,show 2*i/2 = i by omega]

theoremₛ swap_odd_l (c : Nat → Prop) (i : Nat) :
    swap_l c (2*i+1) = pick_l c i := by
  simp only [swap_l,show ¬ (2*i+1) % 2 = 0 by omega,ite_false,show (2*i+1)/2 = i by omega]

theoremₛ swap_involution_l (c : Nat → Prop) (n : Nat) : swap_l c (swap_l c n) = n := by
  have even i : swap_l c (swap_l c (2*i)) = 2*i := by
    rw [swap_even_l]
    by_cases v : c i <;> simp [pick_l,v,swap_even_l,swap_odd_l]
  have odd i : swap_l c (swap_l c (2*i+1)) = 2*i+1 := by
    rw [swap_odd_l]
    by_cases v : c i <;> simp [pick_l,v,swap_even_l,swap_odd_l]
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e | e
  · exact e ▸ even _
  · exact e ▸ odd _

theoremₛ swap_pair_l (c : Nat → Prop) (n : Nat) : swap_l c n / 2 = n/2 := by
  unfold swap_l pick_l
  split <;> split <;> omega

theoremₛ swap_legal_l (c : Nat → Prop) : Legal_l 10 (swap_l c) := by
  constructor
  · intro i j e
    exact (swap_involution_l c i).symm.trans ((congrArg (swap_l c) e).trans (swap_involution_l c j))
  · intro n
    have h := swap_pair_l c n
    omega

theoremₛ swap_empty_l (c : Nat → Prop) (x : Nat) : ¬ Left_l (swap_l c) x :=
  fun left => left (swap_l c x) (swap_involution_l _ _)

theoremₛ swap_gone_l (c : Nat → Prop) (x n : Nat) : Gone_l (swap_l c) n x ↔ swap_l c x < n := by
  constructor
  · rintro ⟨i,h,rfl⟩
    rwa [swap_involution_l]
  · exact fun h => ⟨_,h,swap_involution_l _ _⟩

theoremₛ even_state_l (c : Nat → Prop) (i x : Nat) :
    State_l 10 (swap_l c) (2*i) x ↔ 2*i ≤ x ∧ x < 10*(2*i) := by
  unfold State_l
  rw [swap_gone_l]
  have h := swap_pair_l c x
  omega

/-- 第 2i+1 轮后，除连续的公共尾段外，恰有一个小编号球。 -/
theoremₛ odd_state_l (c : Nat → Prop) (i x : Nat) :
    State_l 10 (swap_l c) (2*i+1) x ↔
      x = pick_l c i ∨ (2*i+2 ≤ x ∧ x < 10*(2*i+1)) := by
  unfold State_l
  rw [swap_gone_l,← swap_odd_l]
  have e : x = swap_l c (2*i+1) ↔ swap_l c x = 2*i+1 :=
    ⟨fun h => (congrArg _ h).trans (swap_involution_l _ _),
      fun h => (swap_involution_l c x).symm.trans (congrArg _ h)⟩
  rw [e]
  have h := swap_pair_l c x
  omega

defₛ SameEven_l (r : Nat → Nat) : Prop :=
  ∀ i x, State_l 10 r (2*i) x ↔ State_l 10 id (2*i) x

theoremₛ swap_same_l (c : Nat → Prop) : SameEven_l (swap_l c) :=
  fun i x => (even_state_l c i x).trans (first_l _ _).symm

private theorem pair_range_l {r} (law : Legal_l 10 r) (even : SameEven_l r)
    {i n} (lo : 2*i ≤ n) (hi : n < 2*(i+1)) :
    r n = 2*i ∨ r n = 2*i+1 := by
  have upper : r n < 2*(i+1) := by
    apply Nat.lt_of_not_ge
    intro out
    have old := (first_l _ _).mpr ⟨out,show r n < 10*(2*(i+1)) by have := law.2 n; omega⟩
    exact ((even _ _).mpr old).2 ⟨n,hi,rfl⟩
  have lower : 2*i ≤ r n := by
    apply Nat.le_of_not_lt
    intro low
    have no : ¬ Gone_l r (2*i) (r n) := by
      rintro ⟨j,l,e⟩
      exact Nat.not_lt_of_ge lo (law.1 e ▸ l)
    exact Nat.not_lt_of_ge ((first_l _ _).mp ((even _ _).mp ⟨by omega,no⟩)).1 low
  omega

/-- 偶数阶段整罐相同的所有合法日程，恰为相邻两次操作的任意独立交换。 -/
theoremₛ even_iff_l (r : Nat → Nat) :
    Legal_l 10 r ∧ SameEven_l r ↔ ∃ c : Nat → Prop, r = swap_l c := by
  constructor
  · rintro ⟨law,e⟩
    let c i := r (2*i+1) = 2*i+1
    have p i : r (2*i) = swap_l c (2*i) ∧ r (2*i+1) = swap_l c (2*i+1) := by
      have x := pair_range_l law e (i := i) (n := 2*i) (by omega) (by omega)
      have y := pair_range_l law e (i := i) (n := 2*i+1) (by omega) (by omega)
      have ne : r (2*i) ≠ r (2*i+1) := fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (law.1 eq)
      rw [swap_even_l,swap_odd_l]
      by_cases h : r (2*i+1) = 2*i+1 <;> simp [pick_l,c,h] <;> omega
    refine ⟨c,funext fun n => ?_⟩
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with b | b
    · exact b ▸ (p _).1
    · exact b ▸ (p _).2
  · rintro ⟨c,rfl⟩
    exact ⟨swap_legal_l c,swap_same_l c⟩

/-- 奇数次操作之后仍在罐中的最小编号。 -/
defₛ Frontier_l (r b : Nat → Nat) : Prop :=
  ∀ i, State_l 10 r (2*i+1) (b i) ∧ ∀ x, State_l 10 r (2*i+1) x → b i ≤ x

theoremₛ frontier_iff_l (c : Nat → Prop) (b : Nat → Nat) :
    Frontier_l (swap_l c) b ↔ b = pick_l c := by
  have best : Frontier_l (swap_l c) (pick_l c) := by
    refine fun i => ⟨(odd_state_l c i _).mpr (Or.inl rfl),fun x v => ?_⟩
    have h := (odd_state_l c i x).mp v
    unfold pick_l at *
    split <;> split at h <;> omega
  constructor
  · exact fun p => funext fun i => Nat.le_antisymm ((p i).2 _ (best i).1) ((best i).2 _ (p i).1)
  · exact fun e => e ▸ best

variable {N : Structure.{u}} {ν : N.Domain} {g : Nat → N.Domain} (Z : N.Models ZF)
  (w : N.IsOmega ν) (inc : Increasing_l N ν g) (sch : Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν g)

include Z w inc sch in
/-- 固定原题所有偶数步的整罐记录，同时固定终态为空。沿奇数步最小编号去
读同一张标记表，得到的消息族恰是原标准系统上的任意相对理想。 -/
theoremₛ urn_classification_l (cnt : ∃ d : Nat → N.Domain, Function.Surjective d)
    (J : (Nat → Prop) → Prop) :
    RelativeIdeal_l (Mv_ssy_d N) J ↔
      ∃ r b : Nat → Nat, Legal_l 10 r ∧ SameEven_l r ∧ (∀ x, ¬ Left_l r x) ∧
        Frontier_l r b ∧ (∀ A s, CanRead_l N (fun i => g (b i)) A s ↔ J s) := by
  rw [pair_classification_l Z w inc cnt sch J]
  constructor
  · rintro ⟨c,p⟩
    exact ⟨_,_,swap_legal_l c,swap_same_l c,swap_empty_l c,(frontier_iff_l c _).mpr rfl,p⟩
  · rintro ⟨r,b,law,even,_,front,p⟩
    obtain ⟨c,rfl⟩ := (even_iff_l r).mp ⟨law,even⟩
    obtain rfl := (frontier_iff_l _ _).mp front
    exact ⟨c,p⟩

include Z w inc sch in
/-- 外部日程给出的最小编号列可以由模型内部统一列出，当且仅当
交换规则在标准系统中。整列可列出时，可读范围回到全部标准系统。 -/
theoremₛ frontier_schedule_l (c : Nat → Prop) {b} (f : Frontier_l (swap_l c) b) :
    Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν (fun i => g (b i)) ↔ Mv_ssy_d N c := by
  obtain rfl := (frontier_iff_l _ _).mp f
  have rise : Increasing_l N ν (fun i => g (pick_l c i)) :=
    ⟨fun i => inc.1 _,fun i j l => inc.2 _ _ (pick_strict_l c i j l)⟩
  rw [← endpoint_iff_l Z w _ rise ν,pair_read_l Z w inc sch c ν]
  simp only [true_and,and_iff_right (full_trace_l Z w)]

include Z w inc sch in
theoremₛ frontier_approximation_l (c : Nat → Prop) (k : Nat) :
    ∃ b : Nat → Prop, (∀ i, i < 2*k → swap_l b i = swap_l c i) ∧
      Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν (fun i => g (pick_l b i)) := by
  let b i := i < k ∧ c i
  refine ⟨b,?_,(frontier_schedule_l Z w inc sch b ((frontier_iff_l _ _).mpr rfl)).mpr
    (ssy_finite_l Z w ⟨k,fun _ h => h.1⟩)⟩
  intro i l
  have hi : i/2 < k := by omega
  by_cases p : c (i/2) <;> simp [swap_l,pick_l,b,hi,p]

end YesMetaZFC.SetTheory.Supertasks.Urn
