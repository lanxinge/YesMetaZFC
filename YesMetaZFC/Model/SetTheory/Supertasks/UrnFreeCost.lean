import YesMetaZFC.Model.SetTheory.Supertasks.UrnCopy

/-! # 固定终态与自由观测时刻的两个精确临界值

若有空余候选的轮次下密度为零，一条任意实现该终态的日程就够。
否则，哪怕只比较固定目标，下密度的两个端点基数也是必要的，
且同时处理逐时变化的目标和可数清单仍然足够。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
open Masks Gamma Classical
universe u

defₛ Fixed_l (I : Type u) (K : Nat) (S : Bits) :=
  ∀ G : I → Plan, (∀ i, Realizes_l K S (G i)) →
    ∃ r, Realizes_l K S r ∧ ∀ i, Approx_l r (fun _ => G i)

defₛ All_l (I : Type u) (K : Nat) (S : Bits) :=
  ∀ G : I → Requests, (∀ i, Valid_l K S (G i)) →
    ∃ r, Realizes_l K S r ∧ ∀ i m, Approx_l r (G i m)

defₛ CoverFixed_l (I : Type u) (K : Nat) (S : Bits) :=
  ∃ F : I → Plan, (∀ i, Realizes_l K S (F i)) ∧
    ∀ g, Realizes_l K S g → ∃ i, Approx_l (F i) (fun _ => g)

defₛ CoverAll_l (I : Type u) (K : Nat) (S : Bits) :=
  ∃ F : I → Plan, (∀ i, Realizes_l K S (F i)) ∧
    ∀ G, Valid_l K S G → ∃ i, ∀ m, Approx_l (F i) (G m)

variable {I : Type u} {K : Nat} {S : Bits}

theoremₛ All_l.fixed_l (h : All_l I K S) : Fixed_l I K S := by
  intro G u
  obtain ⟨r,e,v⟩ := h (fun i _ _ => G i) (fun i _ _ => u i)
  exact ⟨r,e,fun i => v i 0⟩

theoremₛ CoverAll_l.fixed_l (h : CoverAll_l I K S) : CoverFixed_l I K S := by
  obtain ⟨F,e,v⟩ := h
  refine ⟨F,e,fun g u => ?_⟩
  obtain ⟨i,p⟩ := v (fun _ _ => g) (fun _ _ => u)
  exact ⟨i,p 0⟩

theoremₛ Fixed_l.lower_l (h : Fixed_l I K S) (cap : Capacity_l K S)
    (many : ¬ Trace.Low_l (Open_l K S)) : CommonZero_l I := by
  obtain ⟨E,D,g,v⟩ := encode_l cap many
  intro Y
  obtain ⟨x,_,u⟩ := h (fun i => E (Y i)) (fun i => g _)
  exact ⟨D x,fun i => v _ _ (u i)⟩

theoremₛ CoverFixed_l.lower_l (h : CoverFixed_l I K S) (cap : Capacity_l K S)
    (many : ¬ Trace.Low_l (Open_l K S)) : ∃ B : I → Bits, CoversZero_l B := by
  obtain ⟨E,D,g,v⟩ := encode_l cap many
  obtain ⟨F,_,w⟩ := h
  refine ⟨D ∘ F,fun Y => ?_⟩
  obtain ⟨i,p⟩ := w _ (g Y)
  exact ⟨i,v _ _ p⟩

theoremₛ common_upper_l (cap : Capacity_l K S) (h : Hit_l I alphabet_l) : All_l I K S := by
  obtain ⟨r,u,_⟩ := fifo_l cap
  intro G v
  obtain ⟨f,g,p⟩ := h.copies_l (K+5+4) (fun i => note_l K (G i)) (fun i => note_lt_l _ _)
  obtain ⟨y,law,ok⟩ := imitate_l u f g
  exact ⟨y,law,fun i => ok _ (v i) (p i)⟩

theoremₛ cover_upper_l (cap : Capacity_l K S) {F : I → Plan} (h : HitsAll_l F alphabet_l)
    (q : I → I × I) (onto : Function.Surjective q) : CoverAll_l I K S := by
  obtain ⟨r,u,_⟩ := fifo_l cap
  obtain ⟨D,v⟩ := Classical.axiomOfChoice fun i =>
    imitate_l u (F (q i).1) (F (q i).2)
  refine ⟨D,fun i => (v i).1,fun G a => ?_⟩
  obtain ⟨i,j,w⟩ := h.copies_l (K+5+4) (note_l K G) (note_lt_l _ _)
  obtain ⟨z,e⟩ := onto (i,j)
  exact ⟨z,(v z).2 _ a (by simpa only [e] using w)⟩

/-- 一族目标有共同模仿者的判据，非退化时临界值为 𝔡(0)。 -/
theoremₛ common_l (cap : Capacity_l K S)
    (q : I → I × I) (onto : Function.Surjective q) :
    All_l I K S ↔ Trace.Low_l (Open_l K S) ∨ CommonZero_l I := by
  constructor
  · intro a
    exact or_iff_not_imp_left.mpr (a.fixed_l.lower_l cap)
  · rintro (low|v)
    · obtain ⟨r,w,_⟩ := fifo_l cap
      exact fun _ g => ⟨r,w,fun i m => approx_all_l low w (g i m)⟩
    exact common_upper_l cap ((zero_iff_hit_l q onto).mp v)

theoremₛ fixed_common_l (cap : Capacity_l K S)
    (q : I → I × I) (onto : Function.Surjective q) :
    Fixed_l I K S ↔ All_l I K S :=
  ⟨fun h => (common_l cap q onto).mpr (or_iff_not_imp_left.mpr (h.lower_l cap)),All_l.fixed_l⟩

/-- 一族模仿者能处理所有目标的判据，非退化时临界值为 𝔟(0)。 -/
theoremₛ cover_l (cap : Capacity_l K S) (i0 : I)
    (q : I → I × I) (onto : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    CoverAll_l I K S ↔ Trace.Low_l (Open_l K S) ∨ (∃ B : I → Bits, CoversZero_l B) := by
  constructor
  · intro a
    exact or_iff_not_imp_left.mpr (a.fixed_l.lower_l cap)
  · rintro (low|v)
    · obtain ⟨y,t,_⟩ := fifo_l cap
      exact ⟨fun _ => y,fun _ => t,fun _ g => ⟨i0,fun m => approx_all_l low t (g m)⟩⟩
    have e := (dual_endpoint_l (a := 1) (b := 4) (by decide) q onto r seq).mp v
    obtain ⟨F,h⟩ := (cover_iff_hit_l (by decide) q onto r seq).mp e
    exact cover_upper_l cap h q onto

theoremₛ fixed_cover_l (cap : Capacity_l K S) (i0 : I)
    (q : I → I × I) (onto : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    CoverFixed_l I K S ↔ CoverAll_l I K S :=
  ⟨fun h => (cover_l cap i0 q onto r seq).mpr
    (or_iff_not_imp_left.mpr (h.lower_l cap)),CoverAll_l.fixed_l⟩

end YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
