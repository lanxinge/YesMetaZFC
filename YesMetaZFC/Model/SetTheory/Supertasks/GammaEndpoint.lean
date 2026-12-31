import YesMetaZFC.Model.SetTheory.Supertasks.GammaTuples

/-! # 下密度基数 𝔡 的零端点

正阈值用 t/(2(t+2)) 处的无穷多次不等式表示。
t = 2 给出 1/4，t 任意增大时穷尽 1/2 以下所需的精度。
全部推导使用整数计数，适用于能吸收有序对的任意指标类型。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Masks Urn Classical
universe u

defₛ CommonAt_l (I : Type u) (t : Nat) : Prop :=
  ∀ Y : I → Bits, ∃ X : Bits, ∀ i, At_l t X (Y i)

variable {I : Type u} {t : Nat}

defₛ Decodes_l (t d : Nat) (E : Plan → Bits) (D : Bits → Nat → Plan) : Prop :=
  ∀ (f : Plan) (X : Bits), (∀ n, f n < (alphabet_l n)^d) → At_l t X (E f) →
    Often_l (fun n => ∃ j, j < d ∧ D X j n = f n)

private theorem one_l (P : Bits) (l : Nat) :
    ∃ v, ∀ z, P z → tally_l P z = l → v = z := by
  by_cases h : ∃ i, P i ∧ tally_l P i = l
  · obtain ⟨i,u,e⟩ := h
    exact ⟨i,fun z p v => same_rank_l u p (e.trans v.symm)⟩
  · exact ⟨0,fun z p v => (h ⟨z,p,v⟩).elim⟩

private theorem at_scale_l (t : Nat) :
    ∃ c, 0 < c ∧ ∀ d, 0 < d → ∃ C : Nat → Mask, ∀ n X,
      tally_l (fun j => Bad_l (t+1) (c*d*2^n) X (C n j)) ((alphabet_l n)^d) < c+2 := by
  obtain ⟨c,p,a⟩ := tables_l (t+1)
  refine ⟨c,p,fun d l => ?_⟩
  obtain ⟨C,u⟩ := Classical.axiomOfChoice fun n =>
    a (d*2^n) (Nat.mul_pos l (Nat.two_pow_pos _))
  refine ⟨C,fun n X => ?_⟩
  rw [Nat.mul_assoc,alphabet_l,← Nat.pow_mul,Nat.mul_comm (2^n)]
  exact u n X

theoremₛ decoder_l (t : Nat) :
    ∃ d, 0 < d ∧ ∃ E D, Decodes_l t d E D := by
  obtain ⟨c,p,a⟩ := at_scale_l t
  let s := reps_l t
  have ps : 0 < s := by unfold s reps_l; omega
  let d := s*(c+2)
  have pd : 0 < d := Nat.mul_pos ps (by omega : 0 < c+2)
  let b := c*d
  obtain ⟨C,cap⟩ := a d pd
  let W (f : Plan) k := C (k/s) (f (k/s))
  let P (X : Bits) k j := Bad_l (t+1) (span_l b s k) (slice_l X (cut_l b s k)) (C (k/s) j)
  obtain ⟨u,v⟩ := Classical.axiomOfChoice fun X =>
    Classical.axiomOfChoice fun k => Classical.axiomOfChoice (one_l (P X k))
  let D (X : Bits) j n := u X (j%s+s*n) (j/s)
  refine ⟨d,pd,fun f => join_l b s (W f),D,fun f X fit low m => ?_⟩
  obtain ⟨k,g,h⟩ := low.blocks_l (Nat.mul_pos p pd) (s*m)
  change P X k (f (k/s)) at h
  let z := tally_l (P X k) (f (k/s))
  have rank : z < c+2 := Nat.lt_trans (tally_lt_l h (fit _)) (cap _ _)
  let j := k%s + s*z
  have mod := Nat.mod_lt k ps
  have small : j < d := by
    have wz := Nat.mul_le_mul_left s rank
    rw [Nat.mul_succ] at wz
    unfold j d
    omega
  have big : m ≤ k/s :=
    Nat.le_of_not_lt fun x => Nat.not_lt_of_ge g
      (by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul ps).mp x)
  have ir : j%s = k%s ∧ j/s = z := by
    unfold j
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mod,Nat.add_mul_div_left _ _ ps,
      Nat.div_eq_of_lt mod,Nat.zero_add]
    exact ⟨rfl,rfl⟩
  refine ⟨k/s,big,j,small,?_⟩
  change u X (j%s+s*(k/s)) (j/s) = f (k/s)
  rw [ir.1,ir.2,Nat.mod_add_div]
  exact v X k z _ h rfl

theoremₛ CommonAt_l.hit_l (h : CommonAt_l I t) (q : I → I × I)
    (onto : Function.Surjective q) : Hit_l I alphabet_l := by
  obtain ⟨d,_,E,D,recover⟩ := decoder_l t
  refine ListHit_l.single_l (d := d) ?_ (tuples_l q onto _)
  intro Y fit
  obtain ⟨X,x⟩ := h (fun i => E (Y i))
  exact ⟨D X,fun i => recover _ _ (fit i) (x i)⟩

theoremₛ Zero_l.at_l {X Y : Bits} (zero : Zero_l X Y) (p : 0 < t) :
    At_l t X Y := by
  intro b
  obtain ⟨n,l,d⟩ := zero (2*(t+2)) b
  exact ⟨n,l,Nat.le_trans d (Nat.le_mul_of_pos_left n p)⟩

theoremₛ CommonZero_l.at_l (h : CommonZero_l I) (p : 0 < t) : CommonAt_l I t := by
  intro Y
  obtain ⟨X,a⟩ := h Y
  exact ⟨X,fun i => (a i).at_l p⟩

theoremₛ zero_iff_hit_l (q : I → I × I) (onto : Function.Surjective q) :
    CommonZero_l I ↔ Hit_l I alphabet_l :=
  ⟨fun h => (h.at_l (t := 2) (by decide)).hit_l q onto,fun h => h.common_zero_l q onto⟩

/-- 对任何正整数 t，端点和阈值 t/(2t+4) 的严格下界形式等价。
At 要求实际无穷多次达到阈值，故也能处理下极限从上方逼近的边界。 -/
theoremₛ endpoint_l (q : I → I × I) (onto : Function.Surjective q) (p : 0 < t) :
    CommonZero_l I ↔ CommonAt_l I t :=
  ⟨fun h => h.at_l p,fun h => (h.hit_l q onto).common_zero_l q onto⟩

theoremₛ quarter_l (q : I → I × I) (onto : Function.Surjective q) :
    CommonZero_l I ↔
      ∀ Y : I → Bits, ∃ X : Bits, ∀ i, Often_l (fun n => 4*agree_l X (Y i) n ≤ n) := by
  rw [endpoint_l q onto (t := 2) (by decide)]
  have eq (X Y : Bits) : At_l 2 X Y ↔ Often_l (fun n => 4*agree_l X Y n ≤ n) := by
    unfold At_l
    rw [show (fun n => 2*(2+2)*agree_l X Y n ≤ 2*n) = (fun n => 4*agree_l X Y n ≤ n)
      from funext fun n => propext (by omega)]
  simp only [CommonAt_l,eq]

/-- b>0 时恰为 liminf A_n ≤ a/b。误差序列为 1/(k·b)。 -/
defₛ Lower_l (a b : Nat) (X Y : Bits) : Prop :=
  ∀ k : Nat, Often_l (fun n => k*b*agree_l X Y n ≤ (k*a+1)*n)

defₛ CommonLower_l (I : Type u) (a b : Nat) : Prop :=
  ∀ Y : I → Bits, ∃ X : Bits, ∀ i, Lower_l a b X (Y i)

theoremₛ Zero_l.lower_l {X Y : Bits} (h : Zero_l X Y) (a b : Nat) : Lower_l a b X Y := by
  intro k m
  obtain ⟨n,l,g⟩ := h (k*b) m
  exact ⟨n,l,Nat.le_trans g (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))⟩

theoremₛ Lower_l.at_l {a b : Nat} {X Y : Bits} (h : Lower_l a b X Y)
    (below : 2*a < b) : At_l (4*b) X Y := by
  intro m
  obtain ⟨n,l,r⟩ := h 4 m
  have gap : 2*(4*b+2)*(4*a+1) ≤ 4*b*(4*b) := by
    have v := Nat.mul_le_mul_left (4*b+2) (show 2*(4*a+1)+2 ≤ 4*b by omega)
    rw [Nat.mul_add (4*b+2),Nat.add_mul (4*b) 2 (4*b)] at v
    rw [Nat.mul_assoc 2,Nat.mul_left_comm 2]
    omega
  refine ⟨n,l,Nat.le_of_mul_le_mul_left (c := 4*b) ?_ (by omega)⟩
  rw [Nat.mul_left_comm (4*b) (2*(4*b+2))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ r) (by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ gap)

/-- 主定理。直接用任意有理非负阈值的下极限，不要求恰好取到阈值。 -/
theoremₛ rational_endpoint_l {a b : Nat} (q : I → I × I) (onto : Function.Surjective q)
    (below : 2*a < b) : CommonZero_l I ↔ CommonLower_l I a b := by
  constructor
  · intro h Y
    obtain ⟨X,x⟩ := h Y
    exact ⟨X,fun i => (x i).lower_l _ _⟩
  · intro h
    apply (endpoint_l q onto (t := 4*b) (by omega)).mpr
    intro Y
    obtain ⟨X,x⟩ := h Y
    exact ⟨X,fun i => (x i).at_l below⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma
