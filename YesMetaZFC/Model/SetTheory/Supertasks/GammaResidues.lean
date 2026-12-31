import YesMetaZFC.Model.SetTheory.Supertasks.GammaEndpoint

/-! # 下密度的对偶端点与二次命中

先命中越来越长的整段编码，得到无限集 A。对每个 u，模 2^u
总有一个余数使 A 仍在该类内无界。再命中这列余数一次，只需猜对
无穷多个 u，即可把误差压到零。结果的指标集只需吸收有序对。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical
universe u

defₛ HitsAll_l {I : Type u} (F : I → Plan) (h : Plan) : Prop :=
  ∀ x : Plan, (∀ n, x n < h n) → ∃ i, Often_l (fun n => F i n = x n)

defₛ CoversZero_l {I : Type u} (X : I → Bits) : Prop :=
  ∀ Y : Bits, ∃ i, Zero_l (X i) Y

defₛ CoversLower_l {I : Type u} (a b : Nat) (X : I → Bits) : Prop :=
  ∀ Y : Bits, ∃ i, Lower_l a b (X i) Y

variable {I : Type u} {F : I → Plan}

theoremₛ good_residue_l {A : Bits} (h : Often_l A) {m : Nat} (p : 0 < m) :
    ∃ r, r < m ∧ Often_l (fun j => A (m*j+r)) := by
  refine Often_l.finite_l (p := fun r j => A (m*j+r)) ?_
  intro b
  obtain ⟨n,l,v⟩ := h (b*m)
  exact ⟨n/m,(Nat.le_div_iff_mul_le p).mpr l,n%m,Nat.mod_lt _ p,
    by rw [Nat.div_add_mod]; exact v⟩

def pick_l (a : Nat) (g : Plan) (t j : Nat) := 2^(t+a)*j + g (t+a)

/-- 对任意无限集 A ，第二个函数只需来自同一命中族。
每个猜对的模数都给出无穷多个 j。 -/
theoremₛ HitsAll_l.residues_l (hit : HitsAll_l F alphabet_l) {A : Bits}
    (h : Often_l A) (a : Nat) :
    ∃ i, Often_l (fun t => Often_l (fun j => A (pick_l a (F i) t j))) := by
  obtain ⟨r,p⟩ := Classical.axiomOfChoice fun u => good_residue_l h (Nat.two_pow_pos u)
  obtain ⟨i,v⟩ := hit r (fun u => Nat.lt_of_lt_of_le (p u).1
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)))
  refine ⟨i,fun b => ?_⟩
  obtain ⟨u,l,e⟩ := v (b+a)
  refine ⟨u-a,by omega,?_⟩
  dsimp only [pick_l]
  rw [Nat.sub_add_cancel (by omega : a ≤ u),e]
  exact (p u).2

defₛ sample_l (f g : Plan) (x : Nat) : Prop :=
  ∃ t j, ∃ Y : Bits, Inside_l (row_l t j) x ∧
    f (pick_l 3 g t j) = word_l Y (2^(pick_l 3 g t j)) ∧ ¬ Y x

theoremₛ opposite_l {f g : Plan} {Y : Bits} {t j : Nat} (p : 0 < j)
    (hit : f (pick_l 3 g t j) = word_l Y (2^(pick_l 3 g t j))) :
    ∀ x, Inside_l (row_l t j) x → ¬ (sample_l f g x ↔ Y x) := by
  intro x loc same
  have neg : ¬ Y x := by
    intro b
    obtain ⟨s,k,Z,near,h,no⟩ := same.mpr b
    obtain ⟨rfl,rfl⟩ := row_unique_l (loc.unique_l near)
    have fit : stop_l (row_l t j) ≤ 2^(pick_l 3 g t j) :=
      Nat.le_trans (stop_row_le_l t p)
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    exact no ((unpack_l (hit.symm.trans h) x (Nat.lt_of_lt_of_le loc.2 fit)).mp b)
  exact neg (same.mp ⟨t,j,Y,loc,hit,neg⟩)

theoremₛ HitsAll_l.pair_l (hit : HitsAll_l F alphabet_l) :
    CoversZero_l (fun z : I × I => sample_l (F z.1) (F z.2)) := by
  intro Y
  obtain ⟨i,v⟩ := hit (fun n => word_l Y (2^n)) (fun _ => code_lt_l _ _ _)
  obtain ⟨k,good⟩ := hit.residues_l v 3
  refine ⟨(i,k),fun p b => ?_⟩
  obtain ⟨t,high,a⟩ := good p
  obtain ⟨j,l,matchY⟩ := a (b+1)
  have off := opposite_l (f := F i) (g := F k) (Y := Y) (t := t) (j := j) (by omega) matchY
  have highN : b ≤ stop_l (row_l t j) := Nat.le_trans (by omega : b ≤ j)
    (Nat.le_of_lt (Nat.lt_trans (row_large_l t j) (stop_large_l _)))
  refine ⟨_,highN,Nat.le_trans (Nat.mul_le_mul (show p ≤ 2^(t+1) by
    have := Nat.lt_two_pow_self (n := t+1); omega)
    (short_l (P := fun x => sample_l (F i) (F k) x ↔ Y x)
      (fun x u r => off x ⟨u,r⟩))) ?_⟩
  exact Nat.le_of_eq (stop_ratio_l _ _).symm

theoremₛ CoversLower_l.finite_l {a b : Nat} {B : I → Bits}
    (h : CoversLower_l a b B) (below : 2*a < b) :
    ∃ d, 0 < d ∧ ∃ F : I → Nat → Plan, ∀ x : Plan, (∀ n, x n < alphabet_l n) →
      ∃ i j, j < d ∧ Often_l (fun n => F i j n = x n) := by
  obtain ⟨d,p,E,D,dec⟩ := decoder_l (4*b)
  refine ⟨d,p,fun i => D (B i),fun x fit => ?_⟩
  obtain ⟨i,u⟩ := h (E x)
  have g := dec x (B i) (fun n => Nat.lt_of_lt_of_le (fit n)
    (by simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (show 0 < alphabet_l n from Nat.two_pow_pos _) p)) (u.at_l below)
  exact ⟨i,Often_l.finite_l (p := fun j n => D (B i) j n = x n) g⟩

theoremₛ cover_iff_hit_l {a b : Nat} (below : 2*a < b)
    (q : I → I × I) (pair : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    (∃ B : I → Bits, CoversLower_l a b B) ↔ (∃ F : I → Plan, HitsAll_l F alphabet_l) := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨_,_,G,v⟩ := h.finite_l below
    refine ⟨fun i => G (r i).1 (r i).2,fun x f => ?_⟩
    obtain ⟨i,j,_,u⟩ := v x f
    obtain ⟨k,e⟩ := seq (i,j)
    exact ⟨k,by simpa only [e] using u⟩
  · rintro ⟨G,h⟩
    refine ⟨fun i => sample_l (G (q i).1) (G (q i).2),fun Y => ?_⟩
    obtain ⟨z,u⟩ := h.pair_l Y
    obtain ⟨i,e⟩ := pair z
    exact ⟨i,by simpa only [e] using u.lower_l a b⟩

/-- 𝔟(0) = 𝔟(p)，取有理 0 ≤ p < 1/2。 -/
theoremₛ dual_endpoint_l {a b : Nat} (below : 2*a < b)
    (q : I → I × I) (pair : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    (∃ B : I → Bits, CoversZero_l B) ↔ (∃ B : I → Bits, CoversLower_l a b B) := by
  constructor
  · rintro ⟨B,u⟩
    exact ⟨B,fun Y => (u Y).imp (fun _ h => h.lower_l a b)⟩
  · intro H
    obtain ⟨G,h⟩ := (cover_iff_hit_l below q pair r seq).mp H
    refine ⟨fun i => sample_l (G (q i).1) (G (q i).2),fun Y => ?_⟩
    obtain ⟨z,u⟩ := h.pair_l Y
    obtain ⟨i,e⟩ := pair z
    exact ⟨i,by simpa only [e] using u⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma
