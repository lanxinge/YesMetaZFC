import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 有限元关系表给出的反射检验
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω d x δ A n t D p μ E B C : M.Domain}

variable (k₀ : M.Models KP) in
/-- 在给定的传递载体内，用一个临界点和任意高的表检验同一参数。
序数截面和有限元关系截面均用这个临界点。表和可数列都取自 C。 -/
set_predicate Ek_check_d / ek_check_m (ω δ C A) in M using k₀,k₀.1 :=
  ⟪∃ d ∈ δ, ω ∈ d ∧ Ra_card_d(d,C) ∧ (∃ p ∈ C, Ra_cut_d(A,d,p)) ∧
    ∀ x ∈ δ, ∃ μ ∈ δ, x ∈ μ ∧ Ra_card_d(μ,C) ∧ (∃ q ∈ C, Ra_cut_d(A,μ,q)) ∧
      ∃ E ∈ C, Ek_reflect_d(ω,A,d,μ,C,C,E)⟫

/-- 同一载体的同一张表读出两个截面。解释有界字母表上的关系时，
只要把右端取到超过上界，便能在目标测试域里认回原对象。 -/
theoremₛ Ek_check_d.bounded_words_l (ext : Extensional M) (check : Ek_check_d ω δ C A)
    (xd : M.mem x δ) (low : ∀ t, M.mem t A → Eg_tuple_d ω x t) : M.mem A C := by
  haveₛ⟨d,_,_,_,_,all⟩ := check
  haveₛ⟨μ,_,xm,_,_,E,_,refl'⟩ := all _ xd
  haveₛ⟨_,om,table,_,_,_,_,_,_,_,_,⟨B,D,bd,_,dst⟩,_⟩ := refl'
  have eq : A = D := by
    apply ext.eq_of_same_members
    intro t
    refine Iff.trans ?_ (dst t).symm
    refine ⟨fun ta => ⟨?_,ta⟩,And.right⟩
    haveₛ⟨n,nw,fn⟩ := low _ ta
    exact ⟨n,nw,fn.mono_target_l (om.transitive _ xm)⟩
  exact eq.symm ▸ (table.read_l bd).2.1

/-- 超过给定上界的目标截面就是原有界集合。 -/
theoremₛ Ek_check_d.bounded_l (ext : Extensional M) (check : Ek_check_d ω δ C A)
    (xd : M.mem x δ) (low : M.MemberSubset A x) : M.mem A C := by
  haveₛ⟨_,_,_,_,_,all⟩ := check
  haveₛ⟨μ,_,xm,card,⟨q,qc,cap⟩,_⟩ := all _ xd
  have eq : A = q := ext.eq_of_same_members A q fun a =>
    ((ra_cut_iff_l.mp cap a).trans (and_iff_right_of_imp
      fun h => card.2.1.transitive _ xm _ (low _ h))).symm
  exact eq.symm ▸ qc

end YesMetaZFC.SetTheory.LargeCardinal
