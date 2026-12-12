import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSet

/-! # 内部有限实参的有界集合公式

在空程序上调用带语法证书的通用编译器。单点例外作为要跳过的索引集合传入。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sg_any_d / sg_any_m (ω e b n m G u) in M using I :=
  ⟪∀ X R E f x, sfs_space(E, ω, X) → f ∈ E → sfs_entry(b, x, f) →
    (sfs_sat(X, R, E, G, m, u, f) ↔ ∃ i ∈ n, ¬ sfs_eq(i, e) ∧ sfs_entry(i, x, f))⟫

/-- 有限析取的每一行都带有模型内的有界标记。 -/
theorem sg_any_build_l (Z : M.Models ZF) {ω e b n : M.Domain}
    (hw : M.IsOmega ω) (hb : M.mem b ω) (hn : M.mem n ω) :
    ∃ m G u T, Sfm_d I ω m G ∧ Sb_roots_d I G m T ∧ M.mem u T ∧ Sg_any_d I ω e b n m G u := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨z, hF, hT⟩ := sb_empty_l I k hw
  obtain_dep ⟨D, skip⟩ := KP.exists_singleton k e
  obtain_dep ⟨m, G, T, u, _, c, hT', _, uT, trace⟩ :=
    sg_trace_build_l I Z (D := D) hw hb hn hF hT
  refine ⟨m, G, u, T, c.program, hT', uT, fun X R E f x hE hf bx => ?_⟩
  exact (trace.read_l I Z hw hn c.program hE hf bx).trans (exists_congr fun i =>
    and_congr_right fun _ => and_congr (not_congr (skip i)) Iff.rfl)

/-- 在一个共同界内核验有限坐标的值集。试探坐标位于整段实参之后。 -/
theorem sg_set_bounded_l (Z : M.Models ZF) {ω e n j g t : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (ht : M.mem t ω) (hj : M.mem j t) (hg : M.mem g t)
    (nt : M.MemberSubset n t) :
    ∃ m F r T, Sfm_d I ω m F ∧ Sb_roots_d I F m T ∧ M.mem r T ∧
      ∀ {c C A R E f P b}, Spred_d I c C A R → M.TransitiveSet C → M.IsFunctionSpace I E ω C → M.mem f E →
        M.PairMember I j P f → M.PairMember I g b f →
        (Ssat_d I C R E F m r f ↔ M.MemberSubset P b ∧
          ∀ x, M.mem x b → (M.mem x P ↔ ∃ i, M.mem i n ∧ i ≠ e ∧ M.PairMember I i x f)) := by
  let k := ZF.modelsKP Z
  have ne {x} (hx : M.mem x t) : t ≠ x := fun eq => KP.mem_irrefl_d k t (eq.symm ▸ hx)
  obtain_dep ⟨z, hF, hT⟩ := sb_empty_l I k hw
  obtain_dep ⟨D, skip⟩ := KP.exists_singleton k e
  obtain_dep ⟨m, G, U, q, _, c, hU, _, qU, test⟩ := sg_bset_build_l I Z (D := D) hw ht hn
    (hw.transitive k t ht j hj) (hw.transitive k t ht g hg) (ne hj) (ne hg) hF hT
  refine ⟨m, G, q, U, c.program, hU, qU, fun hs tr hE hf jf gf => ?_⟩
  exact (test.read_l I Z hw ht hn hj hg nt c.program hs tr hE hf jf gf).trans
    (and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ =>
      iff_congr Iff.rfl (exists_congr fun i => and_congr_right fun _ => and_congr (not_congr (skip i)) Iff.rfl)))

end YesMetaZFC.SetTheory.Internal
