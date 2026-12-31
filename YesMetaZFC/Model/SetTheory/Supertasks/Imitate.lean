import YesMetaZFC.Model.SetTheory.Supertasks.UrnScales
import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # 由局部选择子得到同时逼近日程 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Selectors Classical
universe u

defₛ Long_l (l : Plan) : Prop := ∀ b, ∃ n, b ≤ n ∧ b ≤ l n

/-- 这个指标类型的任意多列目标是否都有共同的逼近日程。 -/
defₛ CanImitate_l (I : Type u) : Prop :=
  ∀ (K : Nat) (S : Nat → Prop) (r : Plan), Realizes_l K S r →
    ∀ (L : I → Plan) (G : I → Nat → Plan), (∀ i, Long_l (L i)) →
      (∀ i n, Realizes_l K S (G i n)) →
        ∃ y, Realizes_l K S y ∧ ∀ i, Imitates_l y (L i) (G i)

variable {I : Type u} {K : Nat} {S : Nat → Prop} {r : Plan}

private theorem decide_l (pred : Predict_l I) (h : Realizes_l K S r)
    (L : I → Plan) (G : I → Nat → Plan) (big : ∀ i, Long_l (L i))
    (law : ∀ i n, Realizes_l K S (G i n)) :
    ∃ (z : Plan) (f : Nat → Plan), (∀ k, Realizes_l K S (f k)) ∧
      ∀ i, Often_l (fun k => Active_l z k ∧
        ∃ n, InBlock_l k (L i n) ∧ Agree_l (L i n) (f k) (G i n)) := by
  let P (i : I) k := ∃ n, InBlock_l k (L i n)
  have inf i : Often_l (P i) := by
    intro b
    obtain ⟨n,_,v⟩ := big i (scale_l (b+1))
    obtain ⟨k,l,t⟩ := block_exists_l v
    exact ⟨k,l,n,t⟩
  have some i k : ∃ n, P i k → InBlock_l k (L i n) := by
    by_cases yes : P i k
    · exact yes.imp (fun _ v _ => v)
    · exact ⟨0,fun no => (yes no).elim⟩
  obtain ⟨a,j⟩ := Classical.axiomOfChoice (fun i => Classical.axiomOfChoice (some i))
  let v i k := snapshot_l (G i (a i k)) (L i (a i k))
  obtain ⟨z,hit⟩ := pred.isolate_l P v (code_limit_l K) inf (fun i k m =>
    snapshot_bound_l (law i _).1 (j i k m))
  have pick k : ∃ f, Realizes_l K S f ∧ ∀ i, P i k → z k = v i k+1 →
      Agree_l (L i (a i k)) f (G i (a i k)) := by
    by_cases yes : ∃ i, P i k ∧ z k = v i k+1
    · obtain ⟨t,_,e⟩ := yes
      refine ⟨_,law t (a t k),fun i _ b => ?_⟩
      have agree := snapshot_eq_l (r := G t (a t k)) (s := G i (a i k))
        (m := L t (a t k)) (n := L i (a i k)) (Nat.succ.inj (e.symm.trans b))
      exact agree.1 ▸ agree.2
    · exact ⟨r,h,fun i v e => (yes ⟨i,v,e⟩).elim⟩
  obtain ⟨f,selected⟩ := Classical.axiomOfChoice pick
  refine ⟨z,f,fun _ => (selected _).1,fun i => (hit i).mono_l ?_⟩
  rintro k ⟨p,b,e⟩
  exact ⟨b,a i k,j _ _ p,(selected k).2 i p e⟩

/-- 只在启用的分段改写后缀。下一段必留空，故已命中的整个快照都会保留。 -/
private theorem assemble_l (h : Realizes_l K S r) (z : Plan) (F : Nat → Plan)
    (law : ∀ k, Realizes_l K S (F k)) :
    ∃ y, Legal_l K y ∧ (∀ i, S i → Left_l y i) ∧
      ∀ k, Active_l z k → ∀ n, n ≤ scale_l (k+2) → mismatches_l y (F k) n ≤ 2*scale_l k := by
  let R := {t // Realizes_l K S t}
  have choose k (s : R) : ∃ t : R, Agree_l (scale_l k) t.val s.val ∧
      (¬ Active_l z k → t = s) ∧
      (Active_l z k → ∀ n, mismatches_l t.val (F k) n ≤ 2*scale_l k) := by
    by_cases hit : Active_l z k
    · obtain ⟨t,p,a,b,_⟩ := paste_l s.property (law k) (scale_l k)
      exact ⟨⟨t,p⟩,a,fun no => (no hit).elim,fun _ => b⟩
    · exact ⟨s,fun _ _ => rfl,fun _ => rfl,fun bad => (hit bad).elim⟩
  obtain ⟨g,ok⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (choose k)
  let w : Nat → R := Nat.rec ⟨r,h⟩ g
  let y i := (w i).val i
  have link {k m i} (l : k ≤ m) (a : i < scale_l k) : (w m).val i = (w k).val i := by
    induction l with
    | refl => rfl
    | @step j b ih =>
      exact ((ok j (w j)).1 i (Nat.lt_of_lt_of_le a (scale_mono_l b))).trans ih
  have same k : Agree_l (scale_l k) y (w k).val := by
    intro i l
    rcases Nat.le_total k i with a | a
    · exact link a l
    · exact (link a (scale_high_l _)).symm
  refine ⟨y,⟨?_,fun i => (w i).property.1.2 i⟩,?_,?_⟩
  · intro i j e
    have l := scale_high_l (i+j)
    exact (w (i+j)).property.1.1
      (((same (i+j)) i (by omega)).symm.trans (e.trans (same (i+j) j (by omega))))
  · intro i v j
    exact ((iff_of_eq (congrFun (w j).property.2 i)).mpr v) j
  · intro k hit n len
    have eq : w (k+2) = w (k+1) := (ok (k+1) _).2.1 hit.next_blank_l
    have agree : Agree_l n y (w (k+1)).val := by
      rw [← eq]
      exact fun i l => same _ _ (Nat.lt_of_lt_of_le l len)
    rw [mismatch_eq_l agree]
    exact (ok k _).2.2 hit n

theoremₛ imitate_of_predict_l (pred : Predict_l I) : CanImitate_l I := by
  intro K S r h L G big law
  obtain ⟨z,F,t,hit⟩ := decide_l pred h L G big law
  obtain ⟨y,legal,sub,cost⟩ := assemble_l h z F t
  obtain ⟨s,exactS,near⟩ := Urn.repair_l legal sub
  refine ⟨s,exactS,fun i => near.preserves_l ?_⟩
  intro p b
  obtain ⟨j,early⟩ := finite_bound_l (L i) b
  obtain ⟨k,l,a,n,len,agree⟩ := hit i (2*p+b+j)
  have long : k < L i n := Nat.lt_of_lt_of_le
    (Nat.lt_trans (Nat.lt_succ_self k) (scale_high_l (k+1))) len.1
  have late : b ≤ n := Nat.le_of_not_lt fun v =>
    Nat.not_lt_of_ge (Nat.le_trans (by omega : j ≤ k) (Nat.le_of_lt long)) (early n v)
  have e : mismatches_l y (G i n) (L i n) = mismatches_l y (F k) (L i n) := by
    unfold mismatches_l
    apply Nat.le_antisymm
    · exact tally_mono_l fun j t m v => m (v.trans (agree _ t))
    · exact tally_mono_l fun j t m v => m (v.trans (agree _ t).symm)
  refine ⟨n,late,by omega,?_⟩
  rw [e]
  refine Nat.le_trans (Nat.mul_le_mul_left p (cost _ a _ (Nat.le_of_lt len.2))) ?_
  exact block_error_l (by omega : 2*p ≤ k) len

end YesMetaZFC.SetTheory.Supertasks.Urn
