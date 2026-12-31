import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Intervals

/-! # 在每段插入足够多次往返 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {U V W : Path} {s t a b d r n : Nat} {L R : Plan} {x y z : Rat}

theoremₛ left_l (x y : Rat) : Between_l x y x := by unfold Between_l; grind
theoremₛ right_l (x y : Rat) : Between_l x y y := by unfold Between_l; grind
theoremₛ middle_l (x y : Rat) : Between_l x y ((x+y)/2) := by unfold Between_l; grind

theoremₛ start_l (d : Nat) : Build_l d 0 := by
  intro U s x y u _
  let V i := if i ≤ s then U i else y
  refine ⟨V,s+1,fun _ l => ite_eq_left l,Nat.lt_succ_self _,ite_eq_right (by omega : ¬ s+1 ≤ s),
    Nat.le_succ _,?_,fun _ a b => (by omega : False).elim⟩
  intro i l v
  rcases (by omega : i=s ∨ i=s+1) with rfl|rfl
  · simpa only [V,Nat.le_refl,ite_true,u] using left_l x y
  · simpa only [V,show ¬ s+1 ≤ s by omega,ite_false] using right_l x y

theoremₛ Many_l.add_l (h : Many_l U z s t n L R) (start : s ≤ t) (p : t < b) (v : b ≤ a)
    (jump : ¬ Near_l z (U b-U t)) :
    ∃ P Q, Many_l U z s a (n+1) P Q := by
  let P i := if i = n then t else L i
  let Q i := if i = n then b else R i
  refine ⟨P,Q,fun i w => ?_,fun i j l q => ?_,fun i d => ?_⟩
  · by_cases e : i = n
    · subst i
      simp only [P,Q,ite_true]
      exact ⟨start,p,v⟩
    obtain ⟨u,g,x⟩ := h.fit i (by omega)
    simpa only [P,Q,e,ite_false] using And.intro u (And.intro g (Nat.le_trans x (Nat.le_trans (Nat.le_of_lt p) v)))
  · have u := h.fit i (by omega)
    by_cases e : j = n
    · subst j
      simp only [P,Q,ite_true,Nat.ne_of_lt l,ite_false]
      exact u.2.2
    simpa only [P,Q,e,ite_false,show i ≠ n by omega] using h.apart i j l (by omega)
  · by_cases e : i = n
    · subst i; simpa only [P,Q,ite_true] using jump
    simpa only [P,Q,e,ite_false] using h.jump i (by omega)

theoremₛ repeat_l (smaller : Build_l (d+1) r) (u : U s = x) (jump : Jump_l d x y)
    (n : Nat) : ∃ V t, Through_l U V s ∧ V t = x ∧ Region_l V x y s t (d+1) r ∧
      ∃ L R, Many_l V (height_l (d+2)) s t n L R := by
  induction n with
  | zero =>
    refine ⟨U,s,fun _ _ => rfl,u,⟨Nat.le_refl _,?_,?_⟩,id,id,?_,?_,?_⟩
    · intro i l g
      rw [show i = s by omega,u]
      exact left_l x y
    · intro j a b i c v; omega
    · intro i v; omega
    · intro i j z v; omega
    · intro i v; omega
  | succ n ih =>
    obtain ⟨V,t,vs,e,prev,L,R,w⟩ := ih
    let z := (x+y)/2
    have up := jump.middle_l.1
    have down : Jump_l (d+1) z x := up.symm
    obtain ⟨W,b,p,l,q,w1⟩ := smaller V t x z e up
    obtain ⟨Z,a,f,k,g,w2⟩ := smaller W b z x q down
    have old := p.then_l f (Nat.le_of_lt l)
    have carry := (prev.extend_l old).append_l
      ((w1.extend_l f).inside_l (left_l x y) (middle_l x y))
    have done := carry.append_l (w2.inside_l (middle_l x y) (left_l x y))
    refine ⟨Z,a,vs.then_l old prev.length,g,done,?_⟩
    have m : Many_l Z (height_l (d+2)) s t n L R :=
      w.extend_l old (Nat.le_refl _) (Nat.le_refl _)
    apply m.add_l prev.length l (Nat.le_of_lt k)
    rw [old t (Nat.le_refl _),e,f b (Nat.le_refl _),q]
    exact up.large_l

theoremₛ build_l (r d : Nat) : Build_l d r := by
  induction r generalizing d with
  | zero => exact start_l _
  | succ r ih =>
    intro U s x y e jump
    let z := (x+y)/2
    obtain ⟨V,t,u,g,w,L,R,points⟩ := repeat_l (ih (d+1)) e jump (many_l s s)
    obtain ⟨W,b,p,l,q,w1⟩ := ih (d+1) V t x z g jump.middle_l.1
    obtain ⟨Z,a,f,k,v,w2⟩ := ih (d+1) W b z y q jump.middle_l.2
    have old := p.then_l f (Nat.le_of_lt l)
    have carry := (w.extend_l old).append_l
      ((w1.extend_l f).inside_l (left_l x y) (middle_l x y))
    have done := carry.append_l (w2.inside_l (middle_l x y) (right_l x y))
    have st := w.length
    exact ⟨Z,a,u.then_l old st,by omega,v,done.promote_l jump
      (points.extend_l old (Nat.le_refl _) (by omega))⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
