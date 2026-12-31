import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Tree

/-! # 地模型内部有限函数的前缀比较与单步延拓 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset
variable {I : kpair_convention_l.Interpretation M} {ω J F B : M.Domain}
variable (L : Site I ω J F B)

theoremₛ lift_entry_l {f g i x} (s : f ⊑ g) (m : M.PairMember I i x f) :
    M.PairMember I i x g :=
  m.elim fun a h => ⟨a, h.1, s a h.2⟩

theoremₛ sub_fn_l {s t u n m} (f : M.IsSetFunction I s) (g : M.IsSetFunction I u)
    (a : M.IsDomainOf I n s) (b : M.IsDomainOf I m t) (e : s ⊑ u) (d : t ⊑ u)
    (h : n ⊑ m) : s ⊑ t := by
  intro v hv
  obtain ⟨i, x, c⟩ := f.1 v hv
  have z : M.PairMember I i x s := ⟨v, c, hv⟩
  obtain ⟨y, w⟩ := (b i).mp (h i ((a i).mpr ⟨x, z⟩))
  obtain rfl := g.2 i x y (lift_entry_l e z) (lift_entry_l d w)
  obtain ⟨v', c', hv'⟩ := w
  exact I.unique c' c ▸ hv'

theoremₛ ord_cases_l {X i j} (o : M.IsOrdinal X) (a : M.mem i X) (b : M.mem j X) :
    i ⊑ j ∨ M.mem j i := by
  rcases o.wellOrder.linear.compare i a j b with e | l | g
  · exact Or.inl fun x h => (e x).mp h
  · exact Or.inl ((o.mem b).transitive i l)
  · exact Or.inr g

theoremₛ succ_sub_l {i j} (s : M.SuccessorOf j i) : i ⊑ j :=
  fun x h => (s x).mpr (Or.inl h)
theoremₛ succ_mem_l {i j} (s : M.SuccessorOf j i) : M.mem i j :=
  (s i).mpr (Or.inr (fun _ => Iff.rfl))

namespace Site
include L

theoremₛ end_digit_l {s t a n} (d : M.IsDomainOf I n s) (h : Fseq_end_d I ω t s a) :
    M.PairMember I n a t := by
  obtain ⟨_, _, e⟩ := h
  exact e.prefix_sequence.2.2.2.eq L.ext d ▸ e.last_value

theoremₛ end_len_l {s t a n m} (d : M.IsDomainOf I n s) (g : M.IsDomainOf I m t)
    (h : Fseq_end_d I ω t s a) : M.SuccessorOf m n := by
  obtain ⟨j, i, e⟩ := h
  obtain rfl := e.prefix_sequence.2.2.2.eq L.ext d
  obtain rfl := e.source.2.2.2.eq L.ext g
  exact e.length_successor

theoremₛ node_fn_l {s} (a : M.mem s F) : M.IsSetFunction I s := by
  obtain ⟨_, _, f⟩ := (L.seq _).mp a
  exact f.1

theoremₛ eq_digit_l {s t u w i j} (h : Fseq_end_d I ω t s i) (g : Fseq_end_d I ω u s j)
    (a : M.mem w F) (b : t ⊑ w) (c : u ⊑ w) : i = j := by
  obtain ⟨n, m, e⟩ := h
  exact (L.node_fn_l a).2 m i j (lift_entry_l b e.last_value)
    (lift_entry_l c (L.end_digit_l e.prefix_sequence.2.2.2 g))

theoremₛ first_l {s t n m} (hs : M.mem s F) (ht : M.mem t F)
    (a : M.IsDomainOf I n s) (b : M.IsDomainOf I m t) (e : s ⊑ t) (l : M.mem n m) :
    ∃ k, M.mem k ω ∧ ∃ u, M.mem u F ∧ Fseq_end_d I ω u s k ∧ u ⊑ t := by
  obtain ⟨k, v⟩ := (b n).mp l
  obtain ⟨_, _, ft⟩ := (L.seq _).mp ht
  have hk := ft.output_mem_of_pairMember v
  obtain ⟨u, g, w⟩ := L.append_l hs hk
  refine ⟨k, hk, u, g, w, ?_⟩
  intro x hx
  obtain ⟨i, y, c⟩ := (L.node_fn_l g).1 x hx
  have z : M.PairMember I i y t := by
    rcases (w.entries_l I L.ext a i y).mp ⟨x, c, hx⟩ with m' | ⟨rfl, rfl⟩
    · exact lift_entry_l e m'
    · exact v
  obtain ⟨p, hp, h⟩ := z
  exact I.unique hp c ▸ h

theoremₛ step_cases_l {s t k u} (h : Fseq_end_d I ω t s k) (a : M.mem u F)
    (b : u ⊑ t) : u ⊑ s ∨ u = t := by
  obtain ⟨j, i, e⟩ := h
  obtain ⟨n, m, f⟩ := (L.seq _).mp a
  have sub := Fseq_end_d.subset_l I (show Fseq_end_d I ω t s k from ⟨j, i, e⟩)
  rcases ord_cases_l L.ord m e.predecessor_mem_omega with le | lt
  · exact Or.inl (sub_fn_l f.1 e.source.2.2.1 f.2.1 e.prefix_sequence.2.2.2 b sub le)
  · right
    apply sub_eq_l L.ext b
    apply sub_fn_l e.source.2.2.1 e.source.2.2.1 e.source.2.2.2 f.2.1 (sub_refl_l _) b
    intro x z
    rcases (e.length_successor x).mp z with v | v
    · exact (L.ord.mem m).transitive i lt x v
    · exact L.ext.eq_of_same_members x i v ▸ lt

theoremₛ first_or_eq_l {s t} (a : M.mem s F) (b : M.mem t F) (e : s ⊑ t) :
    s = t ∨ ∃ k, M.mem k ω ∧ ∃ u, M.mem u F ∧ Fseq_end_d I ω u s k ∧ u ⊑ t := by
  obtain ⟨n, h, f⟩ := (L.seq _).mp a
  obtain ⟨m, g, d⟩ := (L.seq _).mp b
  rcases ord_cases_l L.ord g h with le | lt
  · exact Or.inl (sub_eq_l L.ext e
      (sub_fn_l d.1 d.1 d.2.1 f.2.1 (sub_refl_l _) e le))
  · exact Or.inr (L.first_l a b f.2.1 d.2.1 e lt)

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver
