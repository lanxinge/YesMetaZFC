import YesMetaZFC.Model.SetTheory.Supertasks.UrnRecords

/-! # 从两次命中恢复一条精确实现终态的历史

先为每一个有限记录选可行代表，然后依照各排长度不断换入目标。
在每个右端，误差至多是左端长度的两倍。最后只在平方数轮次修复终态。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
open Masks Gamma Classical

defₛ Valid_l (K : Nat) (S : Bits) (G : Requests) :=
  ∀ i n, Realizes_l K S (G i n)

variable {K : Nat} {S : Bits} {r : Plan}

theoremₛ select_l (h : Realizes_l K S r) (f g : Plan) :
    ∃ F : Nat → Plan, (∀ k, Realizes_l K S (F k)) ∧
      ∀ t j m, 0 < j → m < 2^t → ∀ G, Valid_l K S G →
        f (addr_l K g t j) = note_l K G (addr_l K g t j) →
          let k := cell_l t j m
          Agree_l (stop_l k) (F k) (G m (stop_l k)) := by
  have token n : ∃ H, Valid_l K S H ∧
      (∀ G, Valid_l K S G → f n = note_l K G n → note_l K H n = note_l K G n) := by
    by_cases hit : ∃ G, Valid_l K S G ∧ f n = note_l K G n
    · obtain ⟨G,v,e⟩ := hit
      exact ⟨G,v,fun _ _ u => e.symm.trans u⟩
    exact ⟨fun _ _ => r,fun _ _ => h,fun G u e => (hit ⟨G,u,e⟩).elim⟩
  obtain ⟨H,rule⟩ := Classical.axiomOfChoice token
  have choose k : ∃ y, Realizes_l K S y ∧ ∀ t j m, m < 2^t → cell_l t j m = k →
      y = H (addr_l K g t j) m (stop_l k) := by
    by_cases used : ∃ t j m, m < 2^t ∧ cell_l t j m = k
    · obtain ⟨t,j,m,l,v⟩ := used
      refine ⟨_,(rule (addr_l K g t j)).1 m (stop_l k),fun a b c z e => ?_⟩
      obtain ⟨rfl,rfl,rfl⟩ := cell_unique_l l z (v.trans e.symm)
      rfl
    exact ⟨r,h,fun t j m l u => (used ⟨t,j,m,l,u⟩).elim⟩
  obtain ⟨F,u⟩ := Classical.axiomOfChoice choose
  refine ⟨F,fun k => (u k).1,fun t j m p l G v e => ?_⟩
  dsimp only
  rw [(u _).2 t j m l rfl]
  exact read_table_l p l ((rule _).2 G v e)
    (fun i n => ((rule _).1 i n).1) (fun i n => (v i n).1)

theoremₛ patch_l (h : Realizes_l K S r) {F : Nat → Plan}
    (law : ∀ k, Realizes_l K S (F k)) :
    ∃ y, Legal_l K y ∧ (∀ x, S x → Left_l y x) ∧
      ∀ k, 0 < k → mismatches_l y (F k) (stop_l k) ≤ 2*stop_l (k-1) := by
  let R := {u // Realizes_l K S u}
  have advance k (s : R) : ∃ t : R, Agree_l (stop_l k) t.val s.val ∧
      ∀ n, mismatches_l t.val (F (k+1)) n ≤ 2*stop_l k := by
    obtain ⟨w,p,a,b,_⟩ := paste_l s.property (law (k+1)) (stop_l k)
    exact ⟨⟨w,p⟩,a,b⟩
  obtain ⟨u,q⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (advance k)
  let w : Nat → R := Nat.rec ⟨r,h⟩ u
  let y i := (w i).val i
  have link {k m i} (l : k ≤ m) (a : i < stop_l k) : (w m).val i = (w k).val i := by
    induction l with
    | refl => rfl
    | @step j b ih =>
      exact ((q j (w j)).1 i (Nat.lt_of_lt_of_le a (stop_le_l b))).trans ih
  have same k : Agree_l (stop_l k) y (w k).val := by
    intro i l
    rcases Nat.le_total k i with a | a
    · exact link a l
    · exact (link a (stop_large_l _)).symm
  refine ⟨y,⟨?_,fun i => (w i).property.1.2 i⟩,?_,?_⟩
  · intro i j e
    have l := stop_large_l (i+j)
    exact (w (i+j)).property.1.1
      (((same (i+j)) i (by omega)).symm.trans (e.trans (same (i+j) j (by omega))))
  · intro i v j
    exact ((iff_of_eq (congrFun (w j).property.2 i)).mpr v) j
  · rintro (_|k) l
    · exact (Nat.not_lt_zero _ l).elim
    rw [mismatch_eq_l (same (k+1))]
    exact (q k (w k)).2 _

/-- 见证日程只由 f、g 和固定背景决定，选择它时还不用知道请求清单。 -/
theoremₛ imitate_l (h : Realizes_l K S r) (f g : Plan) :
    ∃ y, Realizes_l K S y ∧
      ∀ G, Valid_l K S G → Copies_l (K+5+4) (note_l K G) f g →
        ∀ m, Approx_l y (G m) := by
  obtain ⟨F,u,a⟩ := select_l h f g
  obtain ⟨x,law,sub,cost⟩ := patch_l h u
  obtain ⟨y,exactS,close⟩ := Urn.repair_l law sub
  refine ⟨y,exactS,fun G l v m => close.preserves_l ?_⟩
  intro p b
  obtain ⟨t,w,z⟩ := v (2*p+m)
  obtain ⟨j,q,e⟩ := z (b+1)
  have bound := Nat.lt_two_pow_self (n := t)
  have d := a t j m (by omega) (by omega) G l e
  let k := cell_l t j m
  have large : j < k := (cell_large_l t j m).1
  have high := stop_large_l k
  have same : mismatches_l x (G m (stop_l k)) (stop_l k) = mismatches_l x (F k) (stop_l k) := by
    apply Nat.le_antisymm
    · exact tally_mono_l fun i s ne v => ne (v.trans (d i s))
    · exact tally_mono_l fun i s ne v => ne (v.trans (d i s).symm)
  refine ⟨stop_l k,by omega,by simp only [id]; omega,?_⟩
  change p*mismatches_l x (G m (stop_l k)) (stop_l k) ≤ stop_l k
  rw [same]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (cost _ (by omega)))
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (by
    have := Nat.lt_two_pow_self (n := t+1); exact (by omega : p*2 ≤ 2^(t+1)))) ?_
  exact Nat.le_of_eq (stop_ratio_l _ _).symm

end YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
