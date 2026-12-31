import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Align

/-! # 段数相对读取项数的亏损只会增加 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {b f g T d : Plan} {P : Bits} {s t k n i j m : Nat}

theoremₛ attach_l (p : Pieces_l (Gone_l f t) k) (inj : Function.Injective f) :
    Pieces_l (Gone_l f (t+1)) (k+1) := by
  let Q := Tip_l (Gone_l f t)
  have fresh : ¬ Q (f t) := fun ⟨⟨i,l,e⟩,_⟩ => Nat.ne_of_lt l (inj e)
  intro m
  have sub : tally_l (Tip_l (Gone_l f (t+1))) m ≤
      tally_l (fun i => Q i ∨ i = f t) m := by
    apply tally_mono_l
    rintro i _ ⟨a,u⟩
    rcases (gone_succ_l _ _ _).mp a with v|e
    · exact Or.inl ⟨v,fun x => u ((gone_succ_l _ _ _).mpr (Or.inl x))⟩
    exact Or.inr e
  rw [tally_add_l fresh] at sub
  have w : tally_l Q m ≤ k := p m
  split at sub <;> omega

theoremₛ loss_persists_l (p : Pieces_l (Gone_l f s) k) (inj : Function.Injective f)
    (l : s ≤ t) : Pieces_l (Gone_l f t) (k+(t-s)) := by
  induction l with
  | refl => simpa using p
  | @step t l ih =>
    change s ≤ t at l
    exact (attach_l ih inj).weaken_l (by omega)

def required_l (n : Nat) := n + (n+1)*(n+n+3)

/-- 除第一次检查以前的有限时间，逐时刻有效的亏损。 -/
structure Stages_l (b d : Plan) : Prop where
  starts : Starts_l d
  loss : ∀ n t, d (n+1) ≤ t → ∃ k, k+required_l n ≤ t ∧
    ∀ f, Function.Injective f → Within_l b f → Pieces_l (Gone_l f t) k

theoremₛ stages_l (loss : ¬ BoundedLoss_l b) : ∃ d, Stages_l b d := by
  have size n : ∃ t, b t + required_l n ≤ t := by
    apply Classical.byContradiction
    exact fun no => loss ⟨required_l n,fun t =>
      Nat.le_of_not_gt fun l => no ⟨t,Nat.le_of_lt l⟩⟩
  obtain ⟨w,p⟩ := Classical.axiomOfChoice size
  refine ⟨major_l w,⟨rfl,fun n => by rw [major_l]; omega⟩,fun n t late => ?_⟩
  have e := major_above_l w (Nat.lt_succ_self n)
  change w n < major_l w (n+1) at e
  have s := p n
  exact ⟨b (w n)+(t-w n),by omega,fun f inj ok => loss_persists_l (ok (w n)) inj (by omega)⟩

theoremₛ Stages_l.active_l (u : Stages_l b d) (a : d (m+1) ≤ t) :
    ∃ n, m ≤ n ∧ d (n+1) ≤ t ∧ t < d (n+2) := by
  obtain ⟨i,l,p,q⟩ := u.starts.here_l a
  cases i with
  | zero => omega
  | succ i => exact ⟨i,Nat.le_of_succ_le_succ l,p,q⟩

/-- 下一层的开始时间控制本层整段的负项间距。 -/
theoremₛ batches_after_l (d : Plan) :
    ∃ g T, Batch_l (fun _ => 0) g T ∧ ∀ n, d (n+2) ≤ T n := by
  let size n m := m + (n+1)*(m+n+3) + d (n+2) + 1
  let g : Plan := Nat.rec 0 fun n m => m+1+size n m
  let T n := size n (g n)
  refine ⟨g,T,⟨rfl,fun _ => rfl,fun n => ?_,fun n => ?_⟩,fun n => ?_⟩ <;>
    unfold T size <;> omega

defₛ Regular_l (g v : Plan) (i : Nat) := Head_l g (v i)
defₛ Thin_l (g v : Plan) (n i : Nat) := n ≤ v i ∧ ¬ Head_l g (v i)

variable {σ v : Plan}

theoremₛ Stages_l.count_l (h : Stages_l b d) (u : Batch_l (fun _ => 0) g T)
    (wait : ∀ n, d (n+2) ≤ T n) (place : ∀ i, ¬ Head_l g i → σ i = major_l T i)
    (inj : Function.Injective f) (room : Within_l b f)
    (eq : ∀ i, σ (v i) = f i) (start : d (n+1) ≤ t) (stop : t < d (n+2)) :
    (n+1)*(n+n+3) ≤ tally_l (Regular_l g v) t := by
  obtain ⟨k,l,small⟩ := h.loss n t start
  have early : tally_l (fun i => v i < n) t ≤ n := by
    apply inject_count_l v (fun i _ e => e)
    intro i j _ _ _ _ w
    exact inj ((eq _).symm.trans ((congrArg σ w).trans (eq _)))
  have other : tally_l (Thin_l g v n) t ≤ k := by
    apply sparse_count_l inj (small f inj room)
    rintro i j _ _ ⟨a,e⟩ ⟨_,z⟩ p
    rw [← eq,← eq] at p ⊢
    rw [place _ e,place _ z] at p ⊢
    have ij : v i < v j := Nat.lt_of_not_ge fun q => Nat.not_le_of_gt p (major_mono_l T q)
    have q := major_mono_l T ij
    rw [major_l] at q
    have hi := u.mono_l a
    have big := wait n
    omega
  have cover : ∀ i, ¬ Regular_l g v i → (v i < n ∨ Thin_l g v n i) := by
    intro i r
    rcases Nat.lt_or_ge (v i) n with a|a
    · exact Or.inl a
    exact Or.inr ⟨a,r⟩
  have y := tally_cover_l (P := fun i => ¬ Regular_l g v i) (Q := fun i => v i < n) cover t
  have all := tally_compl_l (Regular_l g v) t
  unfold required_l at l
  omega

end YesMetaZFC.SetTheory.Supertasks.Velleman
