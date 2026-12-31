import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.ReturnStep

/-! # 拼成同一个排列，精确计算全部回访时刻的值 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel Arrival Lean.Grind
universe u
variable {b f σ K W R r : Plan} {i j m a u : Nat}

theoremₛ Design_l.assemble_l (d : Design_l b σ K W R) (pos : ∀ t, 1 ≤ b (t+1))
    (p : Function.Injective σ) (jump : ∀ j, R (r j)+W (r j) ≤ r (j+1)) :
    ∃ f, Full_l f ∧ Within_l b f ∧ ∀ j,
      Gone_l f (K (r j)+W (r j)) = Stop_l σ (K (r j)) (W (r j)) (r (j+1)) := by
  let X := Plan × Nat
  let ok (j : Nat) (x : X) := Ready_l b (r j) x.1 x.2
  let T j := K (r j)+W (r j)
  let Q j := Stop_l σ (K (r j)) (W (r j)) (r (j+1))
  have next j (x : X) : ∃ y : X, ok j x →
      ok (j+1) y ∧ Agrees_l x.1 y.1 x.2 ∧ x.2 < y.2 ∧ y.2 = T j ∧ Gone_l y.1 y.2 = Q j := by
    by_cases good : ok j x
    · obtain ⟨g,u,v,w,e⟩ := Ready_l.extend_l good d p (jump j)
      exact ⟨(g,T j),fun _ => ⟨u,v,w,rfl,e⟩⟩
    exact ⟨x,fun a => (good a).elim⟩
  obtain ⟨F,h⟩ := Classical.axiomOfChoice fun j => Classical.axiomOfChoice (next j)
  let x : Nat → X := Nat.rec (id,0) F
  let y j := (x j).1
  let n j := (x j).2
  have valid (j : Nat) : Ready_l b (r j) (y j) (n j) := by
    induction j with
    | zero => exact Ready_l.empty_l pos _
    | succ j ih => exact (h j (x j) ih).1
  have event j : Agrees_l (y j) (y (j+1)) (n j) ∧ n j < n (j+1) ∧
      n (j+1) = T j ∧ Gone_l (y (j+1)) (n (j+1)) = Q j :=
    (h j (x j) (valid j)).2
  have grows : Starts_l n := ⟨rfl,fun j => (event j).2.1⟩
  have chain {j k} (l : j ≤ k) : Agrees_l (y j) (y k) (n j) := by
    induction l with
    | refl => exact fun _ _ => rfl
    | @step k l ih => exact ih.trans_l (event k).1 (grows.le_l l)
  let f i := y (i+1) i
  have stable j : Agrees_l (y j) f (n j) := by
    intro i l
    rcases Nat.le_total j (i+1) with u|u
    · exact chain u i l
    exact (chain u i (grows.high_l (i+1))).symm
  have set j : Gone_l f (T j) = Q j := by
    rw [← (event j).2.2.1,(stable (j+1)).set_l (Nat.le_refl _)]
    exact (event j).2.2.2
  refine ⟨f,⟨?_,?_⟩,?_,set⟩
  · intro i j e
    have hi := grows.high_l (i+j+1)
    rw [stable (i+j+1) i (by omega),stable (i+j+1) j (by omega)] at e
    exact (valid (i+j+1)).full.1 e
  · intro i
    have high (j : Nat) : j ≤ r j := by
      induction j with
      | zero => omega
      | succ j ih =>
        have v := (d.high (r j)).2.2
        have a := jump j
        change j+1 ≤ r (j+1)
        omega
    have mem : Gone_l f (T (i+1)) i := by
      rw [set]
      exact Or.inl (d.cover _ _ (high (i+1)))
    obtain ⟨s,_,e⟩ := mem
    exact ⟨s,e⟩
  intro t
  rw [(stable t).set_l (grows.high_l _)]
  exact (valid t).ok _ (grows.high_l _)

theoremₛ block_identity_l {M : Type u} [IntModule M] (x : Nat → M) (a w n : Nat)
    (l : a+w ≤ n) : mass_l x (Block_l a w) n = total_l (fun i => x (a+i)) w := by
  have eq : Block_l a w = Gone_l (fun i => a+i) w := by
    funext t
    exact propext ⟨fun ⟨_,_⟩ => ⟨t-a,by omega,by change a+(t-a) = t; omega⟩,
      fun ⟨i,h,e⟩ => by change a+i = t at e; unfold Block_l; omega⟩
  rw [eq,← prefix_sum_l x (fun _ _ e => Nat.add_left_cancel e)
    (n := n) (m := w) (f := fun i => a+i) (fun _ q => by omega)]
  rfl

theoremₛ Design_l.identity_l (d : Design_l b σ K W R) (p : Function.Injective σ)
    (q : Function.Injective f) (v : R m+W m ≤ u) {M : Type u} [IntModule M] (x : Nat → M)
    (stop : Gone_l f (K m+W m) = Stop_l σ (K m) (W m) u) :
    total_l (x ∘ f) (K m+W m) =
      total_l (x ∘ σ) (K m)+total_l (fun i => x (u-W m+i)) (W m) := by
  have high i (l : i < K m+W m) : f i < u := by
    apply (d.stop_size_l p v).1
    rw [← stop]
    exact ⟨i,l,rfl⟩
  have small i (l : i < K m) : σ i < u := by
    have := d.bound m _ ⟨i,l,rfl⟩
    omega
  have apart x (l : Gone_l σ (K m) x) : ¬ Block_l (u-W m) (W m) x := by
    have := d.bound m _ l
    exact fun y => Nat.not_le_of_gt (show x < u-W m by omega) y.1
  rw [prefix_sum_l _ q high,stop]
  unfold Stop_l
  rw [mass_union_l x apart,prefix_sum_l _ p small,
    block_identity_l _ _ _ _ (by omega)]

end YesMetaZFC.SetTheory.Supertasks.Velleman
