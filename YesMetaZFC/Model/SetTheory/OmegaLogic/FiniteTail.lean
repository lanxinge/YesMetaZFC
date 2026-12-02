import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 非紧致性所用的内部有限句子

在内部 ω 上积累实际指令。第 n 条句子断言有最大的极限序数 λ，且 λ+n 存在。
句子对全部传递载体正确，因此也能在力迫扩张中读取旧秩层的规范像。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ol_tail_row_d / ol_tail_row_m[𝒞] (ω n i j m F r) in M using I :=
  ⟪∀ X c R E f x y, Smem_d(c, X, R) → (∀ v ∈ X, v ⊆ X) →
    Formula.satisfies_isFunctionSpace_iff(E, ω, X) → f ∈ E → x ∈ X → y ∈ X →
    Formula.satisfies_orderedPairMem_iff(i, x, f) → Formula.satisfies_orderedPairMem_iff(j, y, f) →
    (Ssat_d(X, R, E, F, m, r, f) ↔ Formula.satisfies_isOrdinalAddition_iff(y, x, n))⟫

private set_predicate Ol_tail_build_d / ol_tail_build_m[𝒞] (ω n) in M using I :=
  ⟪∀ i ∈ ω, ∀ j ∈ ω, ¬ Formula.satisfies_extensionalEq_iff_eq(i, j) → ∃ m F r,
    Sfm_d(ω, m, F) ∧ r ∈ m ∧ Ol_tail_row_d(ω, n, i, j, m, F, r)⟫

private theorem ol_tail_build_l (hZF : M.Models ZF) {ω n : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) : Ol_tail_build_d I ω n := by
  let K := ZF.modelsKP hZF
  let w := hω.isOrdinal K
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : UnarySchema 1 := { code := closedₛ ol_tail_build_m 𝒞 (.bound 1) .newest }
  have read k : φ.denote ρ k ↔ Ol_tail_build_d I ω k := readₛ ol_tail_build_sat_l I hZF.1 ..
  apply (read n).mp
  refine hω.induction (fun k => φ.denote ρ k) (ZF.separation_exists_d hZF φ ρ ω) ?_ ?_ n hn
  · intro e he
    apply (read e).mpr
    intro i hi j hj _
    have empty : Sfm_d I ω e e := ⟨num_mem_l hZF.1 hω (show Num_d 0 e from he),
      Structure.IsSequenceOfLength.empty I he, fun _ _ h => h.elim fun p hp => (he p hp.2).elim⟩
    obtain ⟨m, F, h, eq⟩ := sfm_eq_l I hZF hω empty hi hj
    exact ⟨m, F, e, h.program, h.root, fun X _ R E f x y _ _ hE hf _ _ hx hy =>
      (eq X R E f x y hE hf hx hy).trans ((eq_comm).trans (ZF.ordinalAddition_zero_iff hZF I he).symm)⟩
  · intro n hn ih m hnm
    apply (read m).mpr
    intro i hi j hj ne
    obtain ⟨b, hb, hi', hj'⟩ : ∃ b, M.mem b ω ∧ (M.mem i b ∨ i = b) ∧ (M.mem j b ∨ j = b) := by
      rcases w.wellOrder.linear.compare i hi j hj with e | ij | ji
      · exact ⟨j, hj, Or.inr (hZF.1.eq_of_same_members i j e), Or.inr rfl⟩
      · exact ⟨j, hj, Or.inl ij, Or.inr rfl⟩
      · exact ⟨i, hi, Or.inr rfl, Or.inl ji⟩
    obtain ⟨k, hbk, hk⟩ := hω.1.2 b hb
    obtain ⟨s, hks, hs⟩ := hω.1.2 k hk
    have ik : M.mem i k := hi'.elim (fun h => (hbk i).mpr (Or.inl h)) (fun e => e.symm ▸ hbk.predecessor_mem)
    have jk : M.mem j k := hj'.elim (fun h => (hbk j).mpr (Or.inl h)) (fun e => e.symm ▸ hbk.predecessor_mem)
    have nik : i ≠ k := fun e => KP.mem_irrefl_d K k (e ▸ ik)
    have njk : j ≠ k := fun e => KP.mem_irrefl_d K k (e ▸ jk)
    obtain ⟨d, F, r, hF, hr, tail⟩ := (read n).mp ih i hi k hk nik
    let ψ : Formula 1 2 := KP.succ0_m (.bound 1) .newest
    have hc : ψ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
    let v : Fin 2 → M.Domain := Fin.cases k (fun _ => j)
    obtain ⟨d', F', r', b, comp⟩ := source_compile_core_l I hZF hω (source_core_l ψ)
      (source_core_closed_l ψ hc) v hs
      (Fin.cases hks.predecessor_mem (fun _ => (hks j).mpr (Or.inl jk))) hF
    obtain ⟨d'', F'', r'', a, conj⟩ := sfm_and_l I hZF hω b.program (b.span r hr) b.root
    obtain ⟨l, G, q, ex, hex⟩ := sfm_ex_l I hZF hω a.program hk a.root
    refine ⟨l, G, q, ex.program, ex.root, fun X c R E f x y hX tr hE hf hx hy ix jy => ?_⟩
    let nx : Nonempty {x // M.mem x X} := ⟨⟨x, hx⟩⟩
    have step z g (hz : M.mem z X) (up : Senv_update_d I f k z g) :
        Ssat_d I X R E F'' d'' r'' g ↔ M.IsOrdinalAddition I z x n ∧ M.SuccessorOf y z := by
      have hg := (hE g).mpr (up.function_l I ((hE f).mp hf) hk hz)
      have ix' := (up.2 i x).mpr (Or.inr ⟨nik, ix⟩)
      have jy' := (up.2 j y).mpr (Or.inr ⟨njk, jy⟩)
      have kz := (up.2 k z).mpr (Or.inl ⟨rfl, rfl⟩)
      let η : Env (rt_model_l X nx) 2 := ⟨Fin.cases ⟨z, hz⟩ (fun _ => ⟨y, hy⟩), fun _ => ⟨x, hx⟩⟩
      have sat := (comp X R hX.1.2.1 E hE g hg ⟨η.bound, η.free⟩ (Fin.cases kz (fun _ => jy'))).trans
        (source_core_sat_l ψ _)
      have readSucc := (smem_formula_l I hX nx ψ η).symm.trans
        ((KP.succ0_sat_l (rt_model_ext_l hZF.1 tr nx) η (.bound 1) .newest).trans
          (rt_successor_l tr nx hZF.1 (η.bound 1) (η.bound 0)))
      exact (conj X R E g hg).trans (and_congr
        ((b.sat_l I hZF hF hr X R E g).symm.trans (tail X c R E g x z hX tr hE hg hx hz ix' kz))
        (sat.trans readSucc))
    rw [hex X R E f hf, ZF.ordinalAddition_successor_iff hZF I (w.mem hn) hnm]
    constructor
    · rintro ⟨z, g, hz, up, data⟩
      exact ⟨z, (step z g hz up).mp data⟩
    · rintro ⟨z, sum, suc⟩
      have hz := tr y hy z suc.predecessor_mem
      obtain ⟨g, up, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hk hz
      exact ⟨z, g, hz, up, (step z g hz up).mpr ⟨sum, suc⟩⟩

def Ol_last_d (X ℓ : M.Domain) : Prop := M.IsLimitOrdinal ℓ ∧
  ∀ b, M.mem b X → M.IsLimitOrdinal b → M.MemberSubset b ℓ

private set_predicate Ol_last_native_d / ol_last_m (x) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(x) ∧ (∀ b, Formula.satisfies_isLimitOrdinal_iff(b) → b ⊆ x)⟫

private theorem ol_last_read_l (hKP : M.Models KP) {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (η : Env (rt_model_l X nx) 1) :
    Formula.satisfies η (ol_last_m .newest) ↔ Ol_last_d X (η.bound 0).val := by
  rw [ol_last_sat_l]
  refine and_congr (rt_limit_l tr nx hKP (η.bound 0)) ⟨?_, ?_⟩
  · intro h b hb lim z hz
    exact h ⟨b, hb⟩ ((rt_limit_l tr nx hKP ⟨b, hb⟩).mpr lim) ⟨z, tr b hb z hz⟩ hz
  · intro h b lim z hz
    exact h b.val b.property ((rt_limit_l tr nx hKP b).mp lim) z.val hz

/-- 每个内部自然数都有一条实际闭句，识别最大极限序数及其指定有限后继。 -/
theorem ol_tail_sentence_l (hZF : M.Models ZF) {ω n : M.Domain} (hω : M.IsOmega ω) (hn : M.mem n ω) :
    ∃ a m F r, Sformula_d I ω a m F r ∧ ∀ X c R E f, Smem_d I c X R → M.TransitiveSet X →
      M.IsFunctionSpace I E ω X → M.mem f E →
      (Satisfies_d I ω c a f ↔ ∃ x y, M.mem x X ∧ Ol_last_d X x ∧ M.mem y X ∧ M.IsOrdinalAddition I y x n) := by
  let K := ZF.modelsKP hZF
  obtain ⟨i, zi, hi⟩ := hω.1.1
  obtain ⟨j, ij, hj⟩ := hω.1.2 i hi
  have ne : i ≠ j := fun e => zi i (e.symm ▸ ij.predecessor_mem)
  obtain ⟨m, F, r, hF, hr, tail⟩ := ol_tail_build_l I hZF hω hn i hi j hj ne
  let φ : Formula 1 1 := ol_last_m .newest
  have hc : φ.FreeClosed := ol_last_m_freeClosed _ rfl
  obtain ⟨l, G, q, b, comp⟩ := source_compile_core_l I hZF hω (source_core_l φ)
    (source_core_closed_l φ hc) (fun _ => i) hj (fun _ => ij.predecessor_mem) hF
  obtain ⟨v, H, k, h, both⟩ := sfm_and_l I hZF hω b.program (b.span r hr) b.root
  obtain ⟨u, J, s, hJ, exY⟩ := sfm_ex_l I hZF hω h.program hj h.root
  obtain ⟨d, L, t, hL, exX⟩ := sfm_ex_l I hZF hω hJ.program hi hJ.root
  obtain ⟨a, ca⟩ := I.total L t
  have code : Sformula_d I ω a d L t := ⟨ca, hL.program, hL.root⟩
  refine ⟨a, d, L, t, code, fun X c R E f hX tr hE hf => ?_⟩
  have both_read x y g (hx : M.mem x X) (hy : M.mem y X) (hg : M.mem g E)
      (ix : M.PairMember I i x g) (jy : M.PairMember I j y g) :
      Ssat_d I X R E H v k g ↔ M.IsOrdinalAddition I y x n ∧ Ol_last_d X x := by
    let nx : Nonempty {x // M.mem x X} := ⟨⟨x, hx⟩⟩
    let η : Env (rt_model_l X nx) 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
    have sat := (comp X R hX.1.2.1 E hE g hg ⟨η.bound, η.free⟩ (fun _ => ix)).trans (source_core_sat_l φ _)
    exact (both X R E g hg).trans (and_congr
      ((b.sat_l I hZF hF hr X R E g).symm.trans (tail X c R E g x y hX tr hE hg hx hy ix jy))
      (sat.trans ((smem_formula_l I hX nx φ η).symm.trans (ol_last_read_l K tr nx η))))
  rw [satisfies_decode_l I hZF.1 hX.1 code hE, exX X R E f hf]
  constructor
  · rintro ⟨x, g, hx, up, hg⟩
    have fg := (hE g).mpr (up.function_l I ((hE f).mp hf) hi hx)
    obtain ⟨y, g', hy, up', sat⟩ := (exY X R E g fg).mp hg
    have hgg := (hE g').mpr (up'.function_l I ((hE g).mp fg) hj hy)
    have ix := (up'.2 i x).mpr (Or.inr ⟨ne, (up.2 i x).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    have jy := (up'.2 j y).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨sum, last⟩ := (both_read x y g' hx hy hgg ix jy).mp sat
    exact ⟨x, y, hx, last, hy, sum⟩
  · rintro ⟨x, y, hx, last, hy, sum⟩
    obtain ⟨g, up, fg⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hx
    obtain ⟨g', up', fg'⟩ := senv_update_exists_l I hZF fg hj hy
    have ix := (up'.2 i x).mpr (Or.inr ⟨ne, (up.2 i x).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    have jy := (up'.2 j y).mpr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨x, g, hx, up, (exY X R E g ((hE g).mpr fg)).mpr
      ⟨y, g', hy, up', (both_read x y g' hx hy ((hE g').mpr fg') ix jy).mpr ⟨sum, last⟩⟩⟩

end YesMetaZFC.SetTheory.OmegaLogic
