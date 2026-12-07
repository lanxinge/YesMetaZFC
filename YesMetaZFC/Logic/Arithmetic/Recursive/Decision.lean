import YesMetaZFC.Logic.Arithmetic.Recursive.Sets
import YesMetaZFC.Tactic.ObtainDep

/-! # 递归集的特征函数

正反验证器均可执行，并且至少一个必然接受。按证书编号顺次检查，
用接受证书证明搜索可达；函数值直接由这次计算给出。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive
open NatPairing PrimitiveRecursive
set_option autoImplicit false

private noncomputable def Next_d (p : Nat → Bool) (j i : Nat) : Prop := j = i+1 ∧ p i = false

private theorem acc_m (p : Nat → Bool) (i n : Nat) (h : p (i+n) = true) : Acc (Next_d p) i := by
  induction n generalizing i with
  | zero =>
    refine .intro _ ?_
    rintro _ ⟨rfl, hp⟩
    simp_all
  | succ n ih =>
    refine .intro _ ?_
    rintro _ ⟨rfl, _⟩
    apply ih
    simpa only [Nat.succ_add, Nat.add_succ] using h

noncomputable local instance (p : Nat → Bool) : WellFoundedRelation {i // Acc (Next_d p) i} where
  rel := InvImage (Next_d p) Subtype.val
  wf := ⟨fun i => InvImage.accessible Subtype.val i.property⟩

private noncomputable def seek_l (p : Nat → Bool) (i : {i // Acc (Next_d p) i}) : {j // p j = true} :=
  if h : p i.val then ⟨i.val, h⟩ else
    seek_l p ⟨i.val+1, i.property.inv ⟨rfl, Bool.eq_false_iff.mpr h⟩⟩
termination_by i
decreasing_by exact ⟨rfl, Bool.eq_false_iff.mpr h⟩

private noncomputable def witness_l (p : Nat → Bool) (h : ∃ j, p j = true) : {j // p j = true} :=
  seek_l p ⟨0, by obtain ⟨n, hn⟩ := h; exact acc_m p 0 n (by simpa using hn)⟩

/-- 同一特征函数在图可枚举意义下可计算，恰当且仅当该集合正反均可枚举。 -/
theorem RecSet_d.char_iff_m {P : Nat → Prop} {f : Nat → Bool} (e : ∀ i, P i ↔ f i = true) :
    RecSet_d P ↔ Rec_d (fun i => (f i).toNat) := by
  constructor
  · rintro ⟨hp, hn⟩
    have yes := (hp.pre_m primitive_l.left).and_m (RecSet_d.eq_m primitive_l.right (primitive_l.const_m 1)).1
    have no := (hn.pre_m primitive_l.left).and_m (RecSet_d.eq_m primitive_l.right (primitive_l.const_m 0)).1
    apply (yes.or_m no).congr_m
    intro z
    cases b : f (fst_l z) <;> simp [e, b, eq_comm]
  · intro h
    exact (RecSet_d.of_rec_m h).congr_m (fun i => by cases b : f i <;> simp [e, b])

theorem decide_cert_m {P : Nat → Prop} (p q : Nat → Nat)
    (ep : ∀ i, P i ↔ ∃ t, p (pair_l i t) = 1) (eq : ∀ i, (¬ P i) ↔ ∃ t, q (pair_l i t) = 1) :
    ∃ f : Nat → Bool, ∀ i, P i ↔ f i = true := by
  let hit (i t : Nat) := decide (p (pair_l i t) = 1 ∨ q (pair_l i t) = 1)
  have total (i : Nat) : ∃ t, hit i t = true := by
    by_cases h : P i
    · obtain ⟨t, ht⟩ := (ep i).mp h
      exact ⟨t, by simp [hit, ht]⟩
    · obtain ⟨t, ht⟩ := (eq i).mp h
      exact ⟨t, by simp [hit, ht]⟩
  let f (i : Nat) := decide (p (pair_l i (witness_l (hit i) (total i)).val) = 1)
  have e (i : Nat) : P i ↔ f i = true := by
    let t := witness_l (hit i) (total i)
    change P i ↔ decide (p (pair_l i t.val) = 1) = true
    rw [decide_eq_true_eq]
    refine ⟨fun hi => ?_, fun h => (ep i).mpr ⟨_, h⟩⟩
    have h : p (pair_l i t.val) = 1 ∨ q (pair_l i t.val) = 1 := of_decide_eq_true t.property
    exact h.resolve_right (fun hq => (eq i).mpr ⟨_, hq⟩ hi)
  exact ⟨f, e⟩

theorem RecSet_d.characteristic_m {P : Nat → Prop} (hp : RecSet_d P) :
    ∃ f : Nat → Bool, Rec_d (fun i => (f i).toNat) ∧ ∀ i, P i ↔ f i = true := by
  obtain_dep ⟨p, _, ep⟩ := hp.1
  obtain_dep ⟨q, _, eq⟩ := hp.2
  obtain ⟨f, e⟩ := decide_cert_m p q ep eq
  exact ⟨f, (RecSet_d.char_iff_m e).mp hp, e⟩

end YesMetaZFC.Logic.Arithmetic.Recursive
