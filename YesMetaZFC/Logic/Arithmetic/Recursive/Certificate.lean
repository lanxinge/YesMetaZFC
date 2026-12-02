import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Finite

/-! # 用原始递归证书表示可枚举关系和可计算函数 -/
namespace YesMetaZFC.Logic.Arithmetic.Recursive
open NatPairing PrimitiveRecursive
set_option autoImplicit false

/-- 接受条件通过原始递归检查。证书号本身可作无界搜索。 -/
def Ce_d (P : Nat → Prop) : Prop :=
  ∃ v : Nat → Nat, primitive_l v ∧ ∀ x, P x ↔ ∃ t, v (pair_l x t) = 1

/-- 函数图可枚举。输入和输出采用宿主的自然数配对。 -/
def Rec_d (f : Nat → Nat) : Prop := Ce_d (fun x => f (fst_l x) = snd_l x)

/-- 无界搜索只运行一个原始递归检查器，任意接受编号的首分量即输出。 -/
def Search_d (f : Nat → Nat) : Prop :=
  ∃ c : code_m, ∀ x y, f x = y ↔ ∃ t, eval_l c (pair_l x t) = 1 ∧ fst_l t = y

namespace Ce_d
variable {P Q : Nat → Prop}

theorem congr_m (h : Ce_d P) (e : ∀ x, P x ↔ Q x) : Ce_d Q := by
  obtain ⟨v, hv, s⟩ := h
  exact ⟨v, hv, fun x => (e x).symm.trans (s x)⟩

theorem prim_m {v : Nat → Nat} (h : primitive_l v) (e : ∀ x, P x ↔ v x = 1) : Ce_d P :=
  ⟨fun x => v (fst_l x), .comp h .left, fun x => (e x).trans (by simp)⟩

theorem pre_m (h : Ce_d P) {f : Nat → Nat} (hf : primitive_l f) : Ce_d (fun x => P (f x)) := by
  obtain ⟨v, hv, s⟩ := h
  refine ⟨fun x => v (pair_l (f (fst_l x)) (snd_l x)), .comp hv (.pair (.comp hf .left) .right), ?_⟩
  intro x
  simpa only [fst_pair_l, snd_pair_l] using s (f x)

theorem and_m (hP : Ce_d P) (hQ : Ce_d Q) : Ce_d (fun x => P x ∧ Q x) := by
  obtain ⟨v, hv, s⟩ := hP
  obtain ⟨w, hw, t⟩ := hQ
  refine ⟨fun x => v (pair_l (fst_l x) (fst_l (snd_l x))) * w (pair_l (fst_l x) (snd_l (snd_l x))),
    primitive_l.mul_m (.comp hv (.pair .left (primitive_l.fst_m .right)))
      (.comp hw (.pair .left (primitive_l.snd_m .right))), ?_⟩
  intro x
  simp only [s, t, fst_pair_l, snd_pair_l, mul_eq_one_l]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨pair_l a b, by simp [ha, hb]⟩,
    fun ⟨c, ha, hb⟩ => ⟨⟨fst_l c, ha⟩, ⟨snd_l c, hb⟩⟩⟩

theorem ex_m (h : Ce_d P) : Ce_d (fun x => ∃ a, P (pair_l x a)) := by
  obtain ⟨v, hv, s⟩ := h
  refine ⟨fun x => v (pair_l (pair_l (fst_l x) (fst_l (snd_l x))) (snd_l (snd_l x))),
    .comp hv (.pair (.pair .left (primitive_l.fst_m .right)) (primitive_l.snd_m .right)), ?_⟩
  intro x
  simp only [s, fst_pair_l, snd_pair_l]
  exact ⟨fun ⟨a, b, h⟩ => ⟨pair_l a b, by simpa using h⟩, fun ⟨c, h⟩ => ⟨fst_l c, snd_l c, h⟩⟩

private theorem pack_witness_m {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ j < n, ∃ a, P j a) : ∃ t, ∀ j < n, P j (entry_l t j) := by
  have e (k : Nat) (hk : ∀ j < k, ∃ a, P j a) : ∃ f : Nat → Nat, ∀ j < k, P j (f j) := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih (fun j hj => hk j (Nat.lt_trans hj (Nat.lt_succ_self _)))
      obtain ⟨a, ha⟩ := hk k (Nat.lt_succ_self _)
      refine ⟨fun j => if j=k then a else f j, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · simpa only [if_neg (Nat.ne_of_lt hj)] using hf j hj
      · simpa using ha
  obtain ⟨f, hf⟩ := e n h
  exact ⟨pack_l f n, fun j hj => by rw [entry_pack_l f hj]; exact hf j hj⟩

/-- 各个实例的证书按索引打包，原始递归地逐项检查。 -/
theorem all_m (h : Ce_d P) {b : Nat → Nat} (hb : primitive_l b) :
    Ce_d (fun x => ∀ j < b x, P (pair_l x j)) := by
  obtain ⟨v, hv, s⟩ := h
  let check (z : Nat) := v (pair_l (pair_l (fst_l (fst_l z)) (snd_l z))
    (entry_l (snd_l (fst_l z)) (snd_l z)))
  have hc : primitive_l check := .comp hv (.pair (.pair (primitive_l.fst_m .left) .right)
    (primitive_l.entry_m (primitive_l.snd_m .left) .right))
  refine ⟨fun z => all_l check z (b (fst_l z)), hc.all_m primitive_l.id_m (.comp hb .left), ?_⟩
  intro x
  simp only [s, fst_pair_l, all_iff_l, check, snd_pair_l]
  exact ⟨pack_witness_m (b x), fun ⟨t, ht⟩ j hj => ⟨entry_l t j, ht j hj⟩⟩

end Ce_d

namespace Rec_d
variable {f g : Nat → Nat}

theorem prim_m (h : primitive_l f) : Rec_d f :=
  Ce_d.prim_m (primitive_l.eq_test_m (.comp h .left) .right) (by intro x; simp)

theorem graph_m (h : Rec_d f) {p q : Nat → Nat} (hp : primitive_l p) (hq : primitive_l q) :
    Ce_d (fun x => f (p x) = q x) :=
  (Ce_d.pre_m h (.pair hp hq)).congr_m (by intro x; simp)

theorem comp_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => f (g x)) := by
  have h₁ := hg.graph_m (primitive_l.fst_m .left) (.right)
  have h₂ := hf.graph_m (.right) (primitive_l.snd_m .left)
  refine (h₁.and_m h₂).ex_m.congr_m (fun x => ?_)
  simp only [fst_pair_l, snd_pair_l]
  exact ⟨fun ⟨y, e, h⟩ => e.symm ▸ h, fun h => ⟨g (fst_l x), rfl, h⟩⟩

theorem pair_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => pair_l (f x) (g x)) := by
  refine ((hf.graph_m .left (primitive_l.fst_m .right)).and_m
    (hg.graph_m .left (primitive_l.snd_m .right))).congr_m (fun x => ?_)
  exact ⟨fun ⟨a, b⟩ => by
      change pair_l (f (fst_l x)) (g (fst_l x)) = snd_l x
      rw [a, b, pair_unpair_l], fun e =>
    ⟨(fst_pair_l _ _).symm.trans (congrArg fst_l e), (snd_pair_l _ _).symm.trans (congrArg snd_l e)⟩⟩

/-- 用初值、逐步赋值和末值检验一段给定长度的递归。 -/
theorem fold_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => run_l f g (fst_l x) (snd_l x)) := by
  -- 编号 z 记录输入 (a,n)、预期的输出及 n+1 项轨迹 v。
  let a (z : Nat) := fst_l (fst_l (fst_l z))
  let n (z : Nat) := snd_l (fst_l (fst_l z))
  let v (z i : Nat) := entry_l (snd_l z) i
  have aP : primitive_l a := primitive_l.fst_m (primitive_l.fst_m .left)
  have nP : primitive_l n := primitive_l.snd_m (primitive_l.fst_m .left)
  have zP : Ce_d (fun z => f (a z) = v z 0) :=
    hf.graph_m aP (primitive_l.entry_m .right .zero)
  have sP : Ce_d (fun p => g (pair_l (a (fst_l p)) (pair_l (snd_l p) (v (fst_l p) (snd_l p)))) =
      v (fst_l p) (snd_l p+1)) :=
    hg.graph_m (.pair (.comp aP .left) (.pair .right (primitive_l.entry_m (primitive_l.snd_m .left) .right)))
      (primitive_l.entry_m (primitive_l.snd_m .left) (primitive_l.next_m .right))
  have eP : Ce_d (fun z => v z (n z) = snd_l (fst_l z)) :=
    Ce_d.prim_m (primitive_l.eq_test_m (primitive_l.entry_m .right nP) (primitive_l.snd_m .left))
      (by intro z; simp [v])
  refine ((zP.and_m (sP.all_m nP)).and_m eP).ex_m.congr_m (fun p => ?_)
  simp only [a, n, v, fst_pair_l, snd_pair_l]
  let x := fst_l (fst_l p)
  let k := snd_l (fst_l p)
  constructor
  · rintro ⟨t, ⟨h₀, hs⟩, ht⟩
    have h (i : Nat) : i ≤ k → run_l f g x i = entry_l t i := by
      induction i with
      | zero => exact fun _ => h₀
      | succ i ih =>
        intro hi
        rw [run_l, ih (Nat.le_of_succ_le hi)]
        exact hs i hi
    exact (h k (Nat.le_refl _)).trans ht
  · intro h
    refine ⟨pack_l (run_l f g x) (k+1), ⟨?_, ?_⟩, ?_⟩
    · rw [entry_pack_l _ (Nat.zero_lt_succ k)]; rfl
    · intro i hi
      rw [entry_pack_l _ (Nat.lt_trans hi (Nat.lt_succ_self k)), entry_pack_l _ (Nat.succ_lt_succ hi)]
      rfl
    · rwa [entry_pack_l _ (Nat.lt_succ_self k)]

theorem run_m (hf : Rec_d f) (hg : Rec_d g) {a n : Nat → Nat} (ha : Rec_d a) (hn : Rec_d n) :
    Rec_d (fun x => run_l f g (a x) (n x)) := by
  simpa only [fst_pair_l, snd_pair_l] using (hf.fold_m hg).comp_m (ha.pair_m hn)

/-- 函数图的证书与单次无界搜索相互编译。每个输入有接受证书且输出唯一。 -/
theorem search_iff_m : Rec_d f ↔ Search_d f := by
  constructor
  · rintro ⟨v,hv,s⟩
    -- 搜索编号的首分量指定输出，其余部分是该输出的图证书。
    let w (z : Nat) := v (pair_l (pair_l (fst_l z) (fst_l (snd_l z))) (snd_l (snd_l z)))
    have hw : primitive_l w := .comp hv (.pair (.pair .left (primitive_l.fst_m .right)) (primitive_l.snd_m .right))
    obtain ⟨c,ec⟩ := complete_m hw
    refine ⟨c,fun x y => ?_⟩
    have e : f x = y ↔ ∃ t, v (pair_l (pair_l x y) t) = 1 := by
      simpa only [fst_pair_l, snd_pair_l] using s (pair_l x y)
    rw [ec]
    simp only [w, fst_pair_l, snd_pair_l]
    exact ⟨fun eq => by
      obtain ⟨t,ht⟩ := e.mp eq
      exact ⟨pair_l y t, by simpa only [fst_pair_l, snd_pair_l] using ht, fst_pair_l _ _⟩,
      fun ⟨t,ht,eq⟩ => e.mpr ⟨snd_l t, eq ▸ ht⟩⟩
  · rintro ⟨c,s⟩
    let v (z : Nat) := eval_l c (pair_l (fst_l (fst_l z)) (snd_l z)) *
      (if fst_l (snd_l z) = snd_l (fst_l z) then 1 else 0)
    have hv : primitive_l v := primitive_l.mul_m
      (.comp (primitive_m c) (.pair (primitive_l.fst_m .left) .right))
      (primitive_l.eq_test_m (primitive_l.fst_m .right) (primitive_l.snd_m .left))
    refine ⟨v,hv,fun z => ?_⟩
    have flag (t y : Nat) : (if fst_l t = y then 1 else 0) = 1 ↔ fst_l t = y := by
      by_cases e : fst_l t = y <;> simp [e]
    simpa only [v, fst_pair_l, snd_pair_l, mul_eq_one_l, flag] using s (fst_l z) (snd_l z)

end Rec_d
end YesMetaZFC.Logic.Arithmetic.Recursive
