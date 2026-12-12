import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 带谓词的内部有界公式码

沿用原指令和真值表。标记的行只能是原子、标记行上的或非，或带成员保护的
存在量词。成员保护读非对角关系边，赋值更新不得改动界变量。标记集和所有
行号都属于模型，因此检查也适用于模型内部的非标准有限码。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

variable (k : Nat) in
set_predicate Sb_at_d / sb_at_m (F r i j) in M using I, k :=
  ⟪∃ c, st_entry(r, c, F) ∧ Sop_d(c, i, j)⟫

set_predicate Sb_and_d / sb_and_m (F r p q) in M using I :=
  ⟪∃ a b, Sb_at_d[2] (F, a, p, p) ∧ Sb_at_d[2] (F, b, q, q) ∧ Sb_at_d[2] (F, r, a, b)⟫

set_predicate Sb_guard_d / sb_guard_m (F r i j) in M using I :=
  ⟪∃ p a b, Sb_at_d[0] (F, p, i, j) ∧ Sb_at_d[2] (F, a, p, p) ∧
    Sb_at_d[1] (F, b, i, j) ∧ Sb_at_d[2] (F, r, a, b)⟫

set_predicate Sb_bex_d / sb_bex_m (F r i j q) in M using I :=
  ⟪¬ st_eq(i, j) ∧ q ∈ r ∧ ∃ b p,
    Sb_at_d[3] (F, r, i, b) ∧ Sb_and_d(F, b, p, q) ∧ Sb_guard_d(F, p, i, j)⟫

set_predicate Sb_node_d / sb_node_m (F T r) in M using I :=
  ⟪(∃ i j, Sb_at_d[0] (F, r, i, j)) ∨ (∃ i j, Sb_at_d[1] (F, r, i, j)) ∨
    (∃ i ∈ T, ∃ j ∈ T, Sb_at_d[2] (F, r, i, j)) ∨ (∃ i j, ∃ q ∈ T, Sb_bex_d(F, r, i, j, q))⟫

set_predicate Sb_roots_d / sb_roots_m (F n T) in M using I :=
  ⟪T ⊆ n ∧ ∀ r ∈ T, Sb_node_d(F, T, r)⟫

set_predicate Sb_formula_d / sb_formula_m (ω a n F r) in M using I :=
  ⟪Sformula_d(ω, a, n, F, r) ∧ ∃ T, Sb_roots_d(F, n, T) ∧ r ∈ T⟫

theorem Sb_at_d.refs_l (K : M.Models KP) {k ω n F r i j}
    (h : Sb_at_d I k F r i j) (hF : Sfm_d I ω n F) : Sref_d k ω r i j :=
  h.elim fun c h => (hF.2.2 r c h.1).refs_l I K h.2

theorem Sb_bex_d.vars_l (K : M.Models KP) {ω n F r i j q}
    (h : Sb_bex_d I F r i j q) (hF : Sfm_d I ω n F) : M.mem i ω ∧ M.mem j ω := by
  obtain_dep ⟨_, _, _, _, _, _, ⟨_, _, _, a, _, _, _⟩⟩ := h
  exact a.refs_l I K hF

theorem sb_at_rel_l (Z : M.Models ZF) {ω X R E F n H r i j f x y}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_at_d I 0 F r i j)
    (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (hx : M.PairMember I i x f) (hy : M.PairMember I j y f) :
    Ssat_d I X R E F n r f ↔ M.PairMember I x y R :=
  h.elim fun _ h => ssat_rel_l I Z hF hH h.1 h.2 hE hf hx hy

theorem sb_at_eq_l (Z : M.Models ZF) {ω X R E F n H r i j f x y}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_at_d I 1 F r i j)
    (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (hx : M.PairMember I i x f) (hy : M.PairMember I j y f) :
    Ssat_d I X R E F n r f ↔ x = y :=
  h.elim fun _ h => ssat_eq_l I Z hF hH h.1 h.2 hE hf hx hy

theorem sb_at_nor_l (Z : M.Models ZF) {ω X R E F n H r i j f}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_at_d I 2 F r i j) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ ¬ (Ssat_d I X R E F n i f ∨ Ssat_d I X R E F n j f) :=
  h.elim fun _ h => ssat_nor_l I Z hF hH h.1 h.2 hf

theorem sb_and_read_l (Z : M.Models ZF) {ω X R E F n H r p q f}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_and_d I F r p q) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ Ssat_d I X R E F n p f ∧ Ssat_d I X R E F n q f := by
  classical
  obtain_dep ⟨a, b, ha, hb, hr⟩ := h
  rw [sb_at_nor_l I Z hF hH hr hf, sb_at_nor_l I Z hF hH ha hf, sb_at_nor_l I Z hF hH hb hf]
  simp only [or_self, not_or, Classical.not_not]

theorem sb_guard_read_l (Z : M.Models ZF) {ω c X A R E F n H r i j f x y}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_guard_d I F r i j)
    (hX : Spred_d I c X A R) (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (hx : M.PairMember I i x f) (hy : M.PairMember I j y f) :
    Ssat_d I X R E F n r f ↔ M.mem x y := by
  classical
  obtain_dep ⟨p, a, b, hp, ha, hb, hr⟩ := h
  rw [sb_at_nor_l I Z hF hH hr hf, sb_at_nor_l I Z hF hH ha hf, sb_at_eq_l I Z hF hH hb hE hf hx hy,
    sb_at_rel_l I Z hF hH hp hE hf hx hy]
  simpa only [or_self, not_or, Classical.not_not, ((hE f).mp hf).output_mem_of_pairMember hx,
    ((hE f).mp hf).output_mem_of_pairMember hy, true_and] using (spred_read_l I (ZF.modelsKP Z) hX x y).2

/-- 一个有界存在行的见证恰好来自界变量所取集合。 -/
theorem sb_bex_read_l (Z : M.Models ZF) {ω c X A R E F n H r i j q f y}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sb_bex_d I F r i j q)
    (hX : Spred_d I c X A R) (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (hy : M.PairMember I j y f) (sub : M.MemberSubset y X) :
    Ssat_d I X R E F n r f ↔
      ∃ x g, M.mem x y ∧ Senv_update_d I f i x g ∧ Ssat_d I X R E F n q g := by
  have hi := (h.vars_l I (ZF.modelsKP Z) hF).1
  obtain_dep ⟨ne, _, b, p, ⟨e, he, hop⟩, hb, hp⟩ := h
  rw [ssat_exists_l I Z hF hH he hop hf]
  have read x g (hx : M.mem x X) (hg : Senv_update_d I f i x g) :
      Ssat_d I X R E F n b g ↔ M.mem x y ∧ Ssat_d I X R E F n q g := by
    have ge := (hE g).mpr (hg.function_l I ((hE f).mp hf) hi hx)
    exact (sb_and_read_l I Z hF hH hb ge).trans (and_congr
      (sb_guard_read_l I Z hF hH hp hX hE ge ((hg.2 i x).mpr (.inl ⟨rfl, rfl⟩))
        ((hg.2 j y).mpr (.inr ⟨Ne.symm ne, hy⟩))) Iff.rfl)
  exact ⟨fun ⟨x, g, hx, hg, h⟩ => ⟨x, g, ((read x g hx hg).mp h).1, hg, ((read x g hx hg).mp h).2⟩,
    fun ⟨x, g, hx, hg, h⟩ => ⟨x, g, sub x hx, hg, (read x g (sub x hx) hg).mpr ⟨hx, h⟩⟩⟩

end YesMetaZFC.SetTheory.Internal
