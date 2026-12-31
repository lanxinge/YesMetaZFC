import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Choice

/-! # 子树拼合和由好节点反向剪枝 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset
variable {I : kpair_convention_l.Interpretation M} {ω J F B : M.Domain}
variable (L : Site I ω J F B)

defₛ Wide_l (M : Structure.{u}) (J A : M.Domain) : Prop :=
  ∀ D, M.mem D J → ∃ k, M.mem k A ∧ ¬M.mem k D

namespace Site
include L

theoremₛ compare_l {u v t} (a : M.mem u F) (b : M.mem v F) (c : M.mem t F)
    (h : u ⊑ t) (g : v ⊑ t) : u ⊑ v ∨ v ⊑ u := by
  obtain ⟨i, hi, f⟩ := (L.seq _).mp a
  obtain ⟨j, hj, r⟩ := (L.seq _).mp b
  rcases ord_cases_l L.ord hi hj with e | e
  · exact Or.inl (sub_fn_l f.1 (L.node_fn_l c) f.2.1 r.2.1 h g e)
  · exact Or.inr (sub_fn_l r.1 (L.node_fn_l c) r.2.1 f.2.1 g h ((L.ord.mem hi).transitive _ e))

theoremₛ digit_mem_l {s t k} (h : Fseq_end_d I ω t s k) (m : M.mem t F) : M.mem k ω := by
  obtain ⟨_, _, d⟩ := h
  obtain ⟨_, _, f⟩ := (L.seq _).mp m
  exact f.output_mem_of_pairMember d.last_value

theoremₛ proper_step_l {s t k} (h : Fseq_end_d I ω t s k) : ¬t ⊑ s := by
  obtain ⟨j, i, d⟩ := h
  exact fun g => KP.mem_irrefl_d L.kp i
    ((d.prefix_sequence.2.2.2 i).mpr ⟨k, lift_entry_l g d.last_value⟩)

/-- H 的每个值都是一棵以对应直接后继为干的子树。
结论保留反向限制性质，用于从拼树的任意同干加强追回该后继的原见证。 -/
theoremₛ paste_l {P s A H} (p : M.mem P B) (m : M.mem s P)
    (pos : Wide_l M J A) (f : M.IsSetFunctionFromTo I H A B)
    (legs : ∀ k R, M.PairMember I k R H →
      R ⊑ P ∧ ∃ u, Fseq_end_d I ω u s k ∧ Lt_at_d M R u) :
    ∃ Q, M.mem Q B ∧ Q ⊑ P ∧ Lt_at_d M Q s ∧
      ∀ k t, M.mem t Q → Fseq_end_d I ω t s k →
        ∃ R, M.PairMember I k R H ∧ Lt_at_d M R t ∧ ∀ v, M.mem v Q → t ⊑ v → M.mem v R := by
  have z := L.zf
  letₛ Q := ⟪t ∈ P | t = s ∨ ∃ k R, ⟨k, R⟩[_] ∈ H ∧ t ∈ R⟫ using I
  have sub : Q ⊑ P := fun t ht => ((hQ t).mp ht).1
  have inc {k R} (e : M.PairMember I k R H) : R ⊑ Q :=
    fun t ht => (hQ t).mpr ⟨(legs k R e).1 t ht, Or.inr ⟨k, R, e, ht⟩⟩
  have base : M.mem s Q := (hQ s).mpr ⟨m, Or.inl rfl⟩
  have above (t) (ht : M.mem t Q) : s ⊑ t := by
    rcases ((hQ t).mp ht).2 with rfl | ⟨k, R, e, h⟩
    · exact sub_refl_l _
    obtain ⟨u, c, a⟩ := (legs k R e).2
    exact sub_trans_l (c.subset_l I) (a.2 t h)
  have back {k t v} (hv : M.mem v Q) (c : Fseq_end_d I ω t s k) (d : t ⊑ v) :
      ∃ R, M.PairMember I k R H ∧ Lt_at_d M R t ∧ M.mem v R := by
    rcases ((hQ v).mp hv).2 with rfl | ⟨j, R, e, h⟩
    · exact (L.proper_step_l c d).elim
    obtain ⟨u, g, a⟩ := (legs j R e).2
    obtain rfl := L.eq_digit_l c g (L.node_l p (sub _ hv)) d (a.2 _ h)
    obtain rfl := fseq_end_rebuild_l I L.ext c g
    exact ⟨R, e, a, h⟩
  refine ⟨Q, (L.trees Q).mpr ⟨s, base, fun t h => L.node_l p (sub t h), above, ?_, ?_⟩,
    sub, ⟨base, above⟩, ?_⟩
  · intro t ht v hv sv vt
    rcases ((hQ t).mp ht).2 with rfl | ⟨k, R, e, h⟩
    · exact sub_eq_l L.ext sv vt ▸ base
    obtain ⟨u, c, a⟩ := (legs k R e).2
    have b := f.output_mem_of_pairMember e
    rcases L.compare_l hv (L.node_l b a.1) (L.node_l b h) vt (a.2 _ h) with vu | uv
    · rcases L.step_cases_l c hv vu with le | rfl
      · exact sub_eq_l L.ext sv le ▸ base
      · exact inc e _ a.1
    · exact inc e v ((L.data_l b a).2.2.2.1 t h v hv uv vt)
  · intro t ht D hd
    rcases ((hQ t).mp ht).2 with rfl | ⟨k, R, e, h⟩
    · obtain ⟨k, mk, ne⟩ := pos D hd
      obtain ⟨R, _, e⟩ := f.2.2 k mk
      obtain ⟨u, c, a⟩ := (legs k R e).2
      exact ⟨k, L.digit_mem_l c (L.node_l (f.output_mem_of_pairMember e) a.1), ne, u, inc e _ a.1, c⟩
    · obtain ⟨l, w, n, u, g, c⟩ := L.split_l (f.output_mem_of_pairMember e) h hd
      exact ⟨l, w, n, u, inc e _ g, c⟩
  · intro k t h c
    obtain ⟨R, e, a, _⟩ := back h c (sub_refl_l _)
    refine ⟨R, e, a, ?_⟩
    intro v hv d
    obtain ⟨S, g, _, n⟩ := back hv c d
    exact f.1.2 k S R g e ▸ n

/-- 若根节点不好，从每个坏节点删去小的好后继集，留下内部全坏子树。 -/
theoremₛ prune_l {P s G} (p : M.mem P B) (a : Lt_at_d M P s)
    (step : ∀ t, M.mem t P → (∀ A, M.mem A J →
      ∃ k, M.mem k ω ∧ ¬M.mem k A ∧ ∃ u, M.mem u P ∧ Fseq_end_d I ω u t k ∧ M.mem u G) →
        M.mem t G)
    (bad : ¬M.mem s G) :
    ∃ Q, M.mem Q B ∧ Q ⊑ P ∧ ∀ t, M.mem t Q → ¬M.mem t G := by
  have z := L.zf
  letₛ Q := ⟪t ∈ P | ∀ u ∈ P, u ⊆ t → u ∉ G⟫
  have sub : Q ⊑ P := fun t h => ((hQ t).mp h).1
  have no (t) (m : M.mem t Q) := ((hQ t).mp m).2 t (sub t m) (sub_refl_l t)
  refine ⟨Q, (L.trees Q).mpr ⟨s, (hQ s).mpr ⟨a.1, ?_⟩, fun t h => L.node_l p (sub t h),
    fun t h => a.2 t (sub t h), ?_, ?_⟩, sub, no⟩
  · intro u h e
    exact sub_eq_l L.ext (a.2 u h) e ▸ bad
  · intro t ht u hu su ut
    exact (hQ u).mpr ⟨(L.data_l p a).2.2.2.1 t (sub t ht) u hu su ut,
      fun v m d => ((hQ t).mp ht).2 v m (sub_trans_l d ut)⟩
  · intro t ht A ha
    apply Classical.byContradiction
    intro stop
    apply no t ht
    apply step t (sub t ht)
    intro D hd
    obtain ⟨E, hE, e⟩ := L.ideal.1.2.2.2 A D ha hd
    obtain ⟨k, hk, n, u, m, c⟩ := L.split_l p (sub t ht) hE
    refine ⟨k, hk, fun x => n ((e k).mpr (Or.inr x)), u, m, c, ?_⟩
    apply Classical.byContradiction
    intro b
    apply stop
    refine ⟨k, hk, fun x => n ((e k).mpr (Or.inl x)), u, (hQ u).mpr ⟨m, ?_⟩, c⟩
    intro v hv g
    rcases L.step_cases_l c (L.node_l p hv) g with d | rfl
    · exact ((hQ t).mp ht).2 v hv d
    · exact b

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver
