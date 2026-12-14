import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 任意字母表上的无限列首项拼接

有限列沿用 Cons_d；同一图方程也构造无限拼接和首尾分解。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theoremₛ Cons_d.successor_l {ω z a f g i j x} (hw : M.IsOmega ω) (hz : ∀ v, ¬ M.mem v z)
    (hi : M.mem i ω) (sj : M.SuccessorOf j i) (h : Cons_d I z a f g) : M.PairMember I j x g ↔ M.PairMember I i x f := by
  refine (h.2 j x).trans ⟨?_, fun ix => Or.inr ⟨i, ix, sj⟩⟩
  rintro (⟨eq, _⟩ | ⟨k, kx, sk⟩)
  · exact (hz i (eq ▸ sj.predecessor_mem)).elim
  · exact (sj.predecessor_eq hZF.1 (hw.members_areOrdinals (ZF.modelsKP hZF) i hi) sk).symm ▸ kx

theoremₛ cons_omega_l {ω X z a f} (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (ha : M.mem a X) (ff : M.IsSetFunctionFromTo I f ω X) : ∃ g, M.IsSetFunctionFromTo I g ω X ∧ Cons_d I z a f g := by
  obtain_dep ⟨z', hz', hzω⟩ := hw.1.1
  have eq := hZF.1.eq_of_same_members z' z fun x => iff_of_false (hz' x) (hz x); subst z'
  obtainₛ g, fg, graph := ⟪j ∈ ω ↦ x ∈ X |
    (j = z ∧ x = a) ∨ ∃ i, ⟨i, x⟩[_] ∈ f ∧ Formula.satisfies_isSuccessor_iff(j, i)⟫ using I
  case total =>
    intro j hj
    rcases Internal.omega_cases_eq_l (ZF.modelsKP hZF) hw hz hj with rfl | ⟨i, hi, sj⟩
    · exact ⟨a, (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain_dep ⟨x, _, ix⟩ := ff.2.2 i hi
      exact ⟨x, (Or.inr ⟨i, ix, sj⟩)⟩
  case unique =>
    intro j _ x y jx jy
    rcases jx with ⟨eq, rfl⟩ | ⟨i, ix, sj⟩ <;>
      rcases jy with ⟨eq', rfl⟩ | ⟨k, ky, sk⟩
    · rfl
    · exact (hz k (eq ▸ sk.predecessor_mem)).elim
    · exact (hz i (eq' ▸ sj.predecessor_mem)).elim
    · have eq := sj.predecessor_eq hZF.1 (hw.members_areOrdinals (ZF.modelsKP hZF) i (ff.input_mem_of_pairMember ix)) sk
      exact ff.1.2 i x y ix (eq.symm ▸ ky)
  case bound =>
    intro j x _ jx
    exact jx.elim (fun h => h.2.symm ▸ ha) (fun ⟨_, ix, _⟩ => ff.output_mem_of_pairMember ix)
  refine ⟨g, fg, fg.1.1, fun j x => (graph j x).trans (⟨And.right, ?_⟩)⟩
  intro h
  refine ⟨?_, h⟩
  rcases h with ⟨rfl, _⟩ | ⟨i, ix, sj⟩
  · exact hzω
  · obtain_dep ⟨k, sk, hk⟩ := hw.1.2 i (ff.input_mem_of_pairMember ix)
    exact sk.eq hZF.1 sj ▸ hk

theoremₛ tail_omega_l {ω X z f} (hw) (hz : ∀ x, ¬ M.mem x z)
    (ff) : ∃ a g, M.mem a X ∧ M.IsSetFunctionFromTo I g ω X ∧ Cons_d I z a g f := by
  obtain_dep ⟨z', hz', hzω⟩ := hw.1.1
  have eq := hZF.1.eq_of_same_members z' z fun x => iff_of_false (hz' x) (hz x); subst z'
  obtain_dep ⟨a, ha, za⟩ := ff.2.2 z hzω
  obtainₛ g, fg, graph := ⟪i ∈ ω ↦ x ∈ X | ∃ j, Formula.satisfies_isSuccessor_iff(j, i) ∧ ⟨j, x⟩[_] ∈ f⟫ using I
  case total =>
    intro i hi
    obtain_dep ⟨j, sj, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨x, _, jx⟩ := ff.2.2 j hj
    exact ⟨x, ⟨j, sj, jx⟩⟩
  case unique =>
    intro i _ x y ix iy
    obtain_dep ⟨j, sj, jx⟩ := ix
    obtain_dep ⟨k, sk, ky⟩ := iy
    exact ff.1.2 j x y jx (sk.eq hZF.1 sj ▸ ky)
  case bound => exact fun i x _ ix => ix.elim fun _ h => ff.output_mem_of_pairMember h.2
  refine_pack ⟨a, g, ha, fg, ff.1.1, fun j x => ⟨?_, ?_⟩⟩
  · intro jx
    rcases Internal.omega_cases_eq_l (ZF.modelsKP hZF) hw hz (ff.input_mem_of_pairMember jx) with rfl | ⟨i, hi, sj⟩
    · exact Or.inl ⟨rfl, ff.1.2 _ x a jx za⟩
    · exact Or.inr ⟨i, (graph i x).mpr ⟨hi, ⟨j, sj, jx⟩⟩, sj⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, ix, sj⟩)
    · exact za
    · obtain_dep ⟨k, sk, kx⟩ := ((graph i x).mp ix).2
      exact sk.eq hZF.1 sj ▸ kx

end YesMetaZFC.SetTheory.Descriptive
