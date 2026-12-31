import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Construction

/-! # 把有限深度的构造接成同一条有理数路径 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Starts_l (g : Plan) := g 0 = 0 ∧ ∀ i, g i < g (i+1)
defₛ UnitBlocks_l (U : Path) (g : Plan) :=
  ∀ k, U (g (k+1)) = U (g k)+1

variable {g : Plan} {i j m n : Nat}

theoremₛ Starts_l.le_l (h : Starts_l g) (l : i ≤ j) : g i ≤ g j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (h.2 _))

theoremₛ Starts_l.high_l (h : Starts_l g) (i : Nat) : i ≤ g i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (h.2 i)

theoremₛ Starts_l.here_l (h : Starts_l g) (l : g m ≤ n) :
    ∃ k, m ≤ k ∧ g k ≤ n ∧ n < g (k+1) := by
  induction l with
  | refl => exact ⟨m,Nat.le_refl _,Nat.le_refl _,h.2 m⟩
  | step _ ih =>
    obtain ⟨k,u,v,t⟩ := ih
    rcases Nat.eq_or_lt_of_le t with e|s
    · exact ⟨k+1,Nat.le_succ_of_le u,Nat.le_of_eq e.symm,e ▸ h.2 _⟩
    · exact ⟨k,u,Nat.le_succ_of_le v,s⟩

/-- 每块的净增量为 1，深度为块号加一。 -/
theoremₛ path_l :
    ∃ (U : Path) (g : Plan), Starts_l g ∧ UnitBlocks_l U g ∧ Fine_l U := by
  let State := Path × Nat
  have next k (s : State) : ∃ t : State,
      Through_l s.1 t.1 s.2 ∧ s.2 < t.2 ∧ t.1 t.2 = s.1 s.2+1 ∧
      Region_l t.1 (s.1 s.2) (s.1 s.2+1) s.2 t.2 0 (k+1) := by
    obtain ⟨V,b,e,l,v,r⟩ := build_l (k+1) 0 s.1 s.2 _ (s.1 s.2+1) rfl (Or.inl rfl)
    exact ⟨(V,b),e,l,v,r⟩
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice (next k)
  let S : Nat → State := Nat.rec (fun _ => 0,0) f
  let g k := (S k).2
  let W k := (S k).1
  let U i := W i i
  have start : Starts_l g := ⟨rfl,fun k => (ok k (S k)).2.1⟩
  have linked {k n} (l : k ≤ n) : Through_l (W k) (W n) (g k) := by
    induction l with
    | refl => exact fun _ _ => rfl
    | @step i u ih =>
      exact ih.then_l (ok i (S i)).1 (start.le_l u)
  have agree k : Through_l (W k) U (g k) := by
    intro i v
    rcases Nat.le_total k i with l|l
    · exact linked l i v
    exact (linked l i (start.high_l i)).symm
  refine ⟨U,g,start,fun k => ?_,fun d => ⟨g d,fun i l => ?_⟩⟩
  · rw [agree (k+1) _ (Nat.le_refl _),agree k _ (Nat.le_refl _)]
    exact (ok k (S k)).2.2.1
  obtain ⟨k,u,t,q⟩ := start.here_l l
  have region : Region_l (W (k+1)) (W k (g k)) (W k (g k)+1) (g k) (g (k+1)) 0 (k+1) :=
    (ok k (S k)).2.2.2
  exact ⟨g (k+1),(region.extend_l (agree (k+1))).tiles d (Nat.zero_le _) (by omega) i t q⟩

theoremₛ rough_path_l :
    ∃ (U : Path) (g : Plan), Starts_l g ∧ UnitBlocks_l U g ∧
      Vanish_l (step_l U) ∧ Rough_l U := by
  obtain ⟨U,g,v,e,h⟩ := path_l
  exact ⟨U,g,v,e,h.vanish_l,h.rough_l⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
