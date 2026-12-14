import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.Tactic.Witness.Maps

/-! # 模型内部的有限集合与删除归纳

有限性由模型内向某个 n∈ω 的集合编码单射见证。删除一个元素时，将末位移到被删
元素的位置，得到严格减小的界；因此插入归纳只需模型自己的自然数归纳。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Finite_d / finite_m[𝒞] (ω X) in M using I :=
  ⟪∃ n, n ∈ ω ∧ Formula.satisfies_cardinalLessOrEqual_iff(X, n)⟫

end

namespace ZF
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

set_predicate erase_native_d / erase_m (a X Y) in M satisfies erase_native_sat_l :=
  ⟪∀ x3, x3 ∈ Y ↔ x3 ∈ X ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x3, a)⟫

theoremₛ erase_sat_l {n} (ρ : Env M n) (a X Y : Term n) :
    Formula.satisfies ρ (erase_m a X Y) ↔
      ∀ x, M.mem x (Y.eval ρ) ↔ M.mem x (X.eval ρ) ∧ x ≠ a.eval ρ := by
  simp only [erase_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

theoremₛ erase_set_l (a X : M.Domain) : ∃ Y, ∀ x, M.mem x Y ↔ M.mem x X ∧ x ≠ a := by
  obtainₛ Y, hY := ⟪x ∈ X | x ≠ a⟫
  exact ⟨Y, hY⟩

/-- 族中每个成员都含 a 时，删除 a 的像保留该族基数。 -/
theoremₛ erase_family_l {A a} (ha : ∀ X, M.mem X A → M.mem a X) : ∃ E,
    (∀ Y, M.mem Y E ↔ ∃ X, M.mem X A ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ x ≠ a) ∧
      M.CardinalLessOrEqual I A E := by
  obtainₛ E, hE, F, fn, graph := ⟪X ∈ A ↦ Y | ∀ x, x ∈ Y ↔ x ∈ X ∧ x ≠ a⟫ using I
  case total => exact fun X _ => erase_set_l hZF a X
  case unique => exact fun _ _ Y Z h k => hZF.1.eq_of_same_members Y Z fun x => (h x).trans (k x).symm
  refine ⟨E, hE, F, fn, ?_⟩
  intro X Y Z hx hy
  obtain ⟨hX, hXZ⟩ := (graph X Z).mp hx
  obtain ⟨hY, hYZ⟩ := (graph Y Z).mp hy
  apply hZF.1.eq_of_same_members X Y
  intro x
  classical
  by_cases hxa : x = a
  · exact iff_of_true (hxa ▸ ha X hX) (hxa ▸ ha Y hY)
  · exact ⟨fun hx => ((hYZ x).mp ((hXZ x).mpr ⟨hx, hxa⟩)).1,
      fun hy => ((hXZ x).mp ((hYZ x).mpr ⟨hy, hxa⟩)).1⟩

/-- 删除原像 a 后，把原来占用末位 n 的值移到 f(a)。 -/
theoremₛ delete_bound_l {X Y a n s} (hs : M.SuccessorOf s n) (hX : M.CardinalLessOrEqual I X s)
    (ha : M.mem a X) (hY : ∀ x, M.mem x Y ↔ M.mem x X ∧ x ≠ a) : M.CardinalLessOrEqual I Y n := by
  classical
  obtain_dep ⟨F, hF⟩ := hX
  obtain_dep ⟨k, hk, hak⟩ := hF.1.2.2 a ha
  have in_n {x y} (hy : M.PairMember I x y F) (hn : y ≠ n) : M.mem y n :=
    ((hs y).mp (hF.1.output_mem_of_pairMember hy)).elim id (fun h => False.elim (hn (hZF.1.eq_of_same_members y n h)))
  obtainₛ g₀, fn, edge := ⟪x ∈ Y ↦ y ∈ n | (⟨x, n⟩[_] ∈ F ∧ y = k) ∨ (⟨x, y⟩[_] ∈ F ∧ y ≠ n)⟫ using I
  case total =>
    intro x hx
    obtain_dep ⟨y, _, hxy⟩ := hF.1.2.2 x ((hY x).mp hx).1
    by_cases hyn : y = n
    · exact ⟨k, (Or.inl ⟨hyn ▸ hxy, rfl⟩)⟩
    · exact ⟨y, (Or.inr ⟨hxy, hyn⟩)⟩
  case unique =>
    intro x _ y z hy hz
    rcases hy with ⟨hxn, hyk⟩ | ⟨hxy, hyn⟩ <;>
      rcases hz with ⟨hxn', hzk⟩ | ⟨hxz, hzn⟩
    · exact hyk.trans hzk.symm
    · exact False.elim (hzn (hF.1.1.2 x z n hxz hxn))
    · exact False.elim (hyn (hF.1.1.2 x y n hxy hxn'))
    · balance [hF.1.1.2]
  case bound =>
    intro x y hx hy
    rcases hy with ⟨hxn, rfl⟩ | ⟨hxy, hyn⟩
    · apply in_n hak
      intro he
      exact ((hY x).mp hx).2 (hF.2 x a n hxn (he ▸ hak))
    · balance [in_n]
  refine ⟨g₀, fn, ?_⟩
  intro x y v e₁ e₂
  obtain ⟨hx, hxy⟩ := (edge x v).mp e₁
  obtain ⟨hy, hyv⟩ := (edge y v).mp e₂
  rcases hxy with ⟨hxn, hv⟩ | ⟨hxv, _⟩ <;>
    rcases hyv with ⟨hyn, hv'⟩ | ⟨hyv, _⟩
  · balance [hF.2]
  · exact False.elim (((hY y).mp hy).2 (hF.2 y a k (hv ▸ hyv) hak))
  · exact False.elim (((hY x).mp hx).2 (hF.2 x a k (hv' ▸ hxv) hak))
  · balance [hF.2]

/-- 新元素使用末位，旧元素保留原单射值。 -/
theoremₛ insert_bound_l {X Y a n s} (hs) (hX : M.CardinalLessOrEqual I X n)
    (hY : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = a) : M.CardinalLessOrEqual I Y s := by
  classical
  obtain_dep ⟨F, hF⟩ := hX
  have hn x (hx : M.PairMember I x n F) : False := KP.mem_irrefl_d (ZF.modelsKP hZF) n (hF.1.output_mem_of_pairMember hx)
  obtainₛ g₀, fn, edge := ⟪x ∈ Y ↦ y ∈ s | (x = a ∧ y = n) ∨ (x ≠ a ∧ ⟨x, y⟩[_] ∈ F)⟫ using I
  case total =>
    intro x hx
    by_cases he : x = a
    · exact ⟨n, (Or.inl ⟨he, rfl⟩)⟩
    · obtain_dep ⟨y, _, hy⟩ := hF.1.2.2 x (((hY x).mp hx).resolve_right he)
      exact ⟨y, (Or.inr ⟨he, hy⟩)⟩
  case unique =>
    intro x _ y z hy hz
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact hy.2.trans hz.2.symm
    · exact False.elim (hz.1 hy.1)
    · exact False.elim (hy.1 hz.1)
    · exact hF.1.1.2 x y z hy.2 hz.2
  case bound =>
    intro x y _ hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, hy⟩
    · exact hs.predecessor_mem
    · exact (hs y).mpr (Or.inl (hF.1.output_mem_of_pairMember hy))
  refine ⟨g₀, fn, ?_⟩
  intro x y v e₁ e₂
  obtain ⟨_, hx⟩ := (edge x v).mp e₁
  obtain ⟨_, hy⟩ := (edge y v).mp e₂
  rcases hx with ⟨hxa, hv⟩ | ⟨_, hxv⟩ <;>
    rcases hy with ⟨hya, hv'⟩ | ⟨_, hyv⟩
  · exact hxa.trans hya.symm
  · exact False.elim (hn y (hv ▸ hyv))
  · exact False.elim (hn x (hv' ▸ hxv))
  · balance [hF.2]

theoremₛ finite_empty_l {ω E} (hω : M.IsOmega ω) (he : ∀ x, ¬ M.mem x E) : Finite_d I ω E := by
  obtain_dep ⟨e, _, heω⟩ := hω.1.1
  exact ⟨e, heω, exists_inclusionInjection hZF I (fun x hx => False.elim (he x hx))⟩

theoremₛ finite_insert_l {ω X Y a} (hω) (hX : Finite_d I ω X)
    (hY : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = a) : Finite_d I ω Y := by
  obtain_dep ⟨n, hn, hX⟩ := hX
  obtain_dep ⟨s, hs, hsω⟩ := hω.1.2 n hn
  exact ⟨s, hsω, by balance [insert_bound_l]⟩

theoremₛ finite_countable_l {ω X} (hω hX) : M.CardinalLessOrEqual I X ω := by
  obtain_dep ⟨n, hn, F, hF⟩ := hX
  obtainₛ G, hG := ⟪n ↪ ω⟫ using I via (hω.transitive (ZF.modelsKP hZF) n hn)
  balance [exists_compositionInjection]

theoremₛ finite_subset_l {ω X Y} (hX) (hY : M.MemberSubset Y X) : Finite_d I ω Y := by
  obtain_dep ⟨n, hn, F, hF⟩ := hX
  obtainₛ G, hG := ⟪Y ↪ X⟫ using I via hY
  exact ⟨n, hn, exists_compositionInjection hZF I hG hF⟩

/-- 对实际公式的有限集合插入归纳，允许模型内部的非标准有限集合。 -/
theoremₛ finite_ind_l .. (hω) {k} (φ : UnarySchema k) (ρ : Env M k)
    (he : ∀ E, (∀ x, ¬ M.mem x E) → φ.denote ρ E)
    (hi : ∀ X a Y, Finite_d I ω X → φ.denote ρ X →
      (∀ x, M.mem x Y ↔ M.mem x X ∨ x = a) → φ.denote ρ Y) :
    ∀ X, Finite_d I ω X → φ.denote ρ X := by
  let ψ : UnarySchema k := {
    code := closedₛ .forallE (.imp (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 1))
      (φ.code.erase.rename BoundEmbedding.unaryUnderOne)) }
  have hψ n : ψ.denote ρ n ↔ ∀ X, M.CardinalLessOrEqual I X n → φ.denote ρ X := by
    have henv X : ((ρ.push n).push X).reindex BoundEmbedding.unaryUnderOne = ρ.push X := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
    simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_cardinalLessOrEqual_iff I hZF.1, Formula.satisfies_rename, henv]
    rfl
  have hall : ∀ n, M.mem n ω → ∀ X, M.CardinalLessOrEqual I X n → φ.denote ρ X := by
    apply hω.induction (fun n => ∀ X, M.CardinalLessOrEqual I X n → φ.denote ρ X)
    · obtainₛ D, hD := ⟪n ∈ ω | hψ(n)⟫
      exact ⟨D, hD⟩
    · intro e h0 X ⟨F, hF⟩
      apply he X
      intro x hx
      obtain_dep ⟨y, hy, _⟩ := hF.1.2.2 x hx
      balance [h0]
    · intro n hn ih s hs X hX
      classical
      by_cases hx : ∃ a, M.mem a X
      · obtain_dep ⟨a, ha⟩ := hx
        obtain_dep ⟨Y, hY⟩ := erase_set_l hZF a X
        have hYn := delete_bound_l I hZF hs hX ha hY
        apply hi Y a X ⟨n, hn, hYn⟩ (ih Y hYn)
        intro x
        rw [hY x]
        exact ⟨fun hx => (Classical.em (x = a)).elim (fun h => Or.inr h) (fun h => Or.inl ⟨hx, h⟩),
          fun h => h.elim And.left (fun h => h ▸ ha)⟩
      · exact he X (fun x hx' => hx ⟨x, hx'⟩)
  exact fun X ⟨n, hn, hX⟩ => hall n hn X hX

theoremₛ finite_union_l {ω X Y Z} (hω hX) (hY : Finite_d I ω Y)
    (hZ : M.IsUnionOfTwo Z X Y) : Finite_d I ω Z := by
  let ρ : Env M 2 := (⟨fun _ => Y, fun _ => Y⟩ : Env M 1).push ω
  let φ : UnarySchema 2 := {
    code := closedₛ .forallE (.imp (.forallE (.iff (.mem .newest (.bound 1))
      (.disj (.mem .newest (.bound 2)) (.mem .newest (.bound 4)))))
      (finite_m 𝒞 (.bound 2) .newest)) }
  have hφ A : φ.denote ρ A ↔ ∀ Z, M.IsUnionOfTwo Z A Y → Finite_d I ω Z := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff, finite_sat_l I hZF.1]
    rfl
  apply (hφ X).mp (finite_ind_l I hZF hω φ ρ ?_ ?_ X hX) Z hZ
  · intro E hE
    apply (hφ E).mpr
    intro A hA
    have heq : A = Y := hZF.1.eq_of_same_members A Y (fun x => (hA x).trans
      ⟨fun h => h.elim (fun h => False.elim (hE x h)) id, Or.inr⟩)
    exact heq ▸ hY
  · intro A a C _ ih hC
    apply (hφ C).mpr
    intro D hD
    obtainₛ T, hT := ⟪A ∪ Y⟫
    apply finite_insert_l I hZF hω ((hφ A).mp ih T hT)
    intro x
    rw [hD x, hC x, hT x]
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
      (fun h => Or.inl (Or.inr h)), fun h => h.elim
        (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (fun h => Or.inl (Or.inr h))⟩

/-- 有限序数的严格大小关系，由删除末点的归纳得到。 -/
theoremₛ finite_ordinal_not_le_l .. (hω) :
    ∀ n, M.mem n ω → ∀ m, M.mem m n → ¬ M.CardinalLessOrEqual I n m := by
  let K := ZF.modelsKP hZF
  apply hω.induction (fun n => ∀ m, M.mem m n → ¬ M.CardinalLessOrEqual I n m)
  · obtainₛ D, hD := ⟪n ∈ ω | ∀ m ∈ n, ¬ Formula.satisfies_cardinalLessOrEqual_iff(n, m)⟫ using I
    exact ⟨D, hD⟩
  · exact fun e he m hm => (he m hm).elim
  · intro n hn ih s hs m hm ⟨F, hF⟩
    have sub : M.MemberSubset m n := ((hs m).mp hm).elim
      ((hω.members_areOrdinals K n hn).transitive m) (fun e x h => (e x).mp h)
    obtainₛ _, hsub := ⟪m ↪ n⟫ using I via sub
    have bound := ZF.exists_compositionInjection hZF I hF hsub
    classical
    by_cases hn' : ∃ j, M.mem j n
    · obtain ⟨j, _, hj⟩ := hω.exists_predecessor_of_mem_of_nonempty hZF hn hn'
      have erase x : M.mem x n ↔ M.mem x s ∧ x ≠ n :=
        ⟨fun hx => ⟨(hs x).mpr (Or.inl hx), fun e => KP.mem_irrefl_d K n (e ▸ hx)⟩,
         fun ⟨hx, ne⟩ => ((hs x).mp hx).resolve_right (fun e => ne (hZF.1.eq_of_same_members x n e))⟩
      exact ih j hj.predecessor_mem (ZF.delete_bound_l I hZF hj bound hs.predecessor_mem erase)
    · obtain ⟨_, h⟩ := bound
      obtain ⟨x, hx, _⟩ := h.1.2.2 n hs.predecessor_mem
      exact hn' ⟨x, hx⟩


end ZF
end YesMetaZFC.SetTheory
