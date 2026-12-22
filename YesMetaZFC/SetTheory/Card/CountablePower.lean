import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Cantor

/-! # 可数次幂不增大的大小界

可数闭壳和覆盖中的可数交论证共用这个基数条件。
对任意无限基数 ν，取幂集的基数即可得到严格大于 ν 的界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Ca_count_bound_d (ω μ : M.Domain) : Prop :=
  ∀ F, M.IsFunctionSpace I F ω μ → M.CardinalLessOrEqual I F μ

theoremₛ ZF.count_power_l (Z : M.Models ZF) {ω μ ν P} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω ν) (power : M.IsPowerSetOf P ν) (eq : M.Equinumerous I μ P) :
    Ca_count_bound_d I ω μ := by
  intro F space
  obtainₛ H, hs := ⟪ω ⟶ P⟫ using I
  obtain_dep ⟨_, bij⟩ := ZF.equinumerous_functionSpace Z I space hs (Structure.Equinumerous.refl Z I ω) eq
  obtain_dep ⟨_, inj⟩ := ZF.power_function_bound_l I Z hw inf inf.2 power hs
  obtain_dep ⟨_, rev⟩ := eq.symm Z I
  obtain_dep ⟨_, fh⟩ := ZF.exists_compositionInjection Z I bij.1 inj
  exact ZF.exists_compositionInjection Z I fh rev.1

theoremₛ ZFC.count_bound_l (C : M.Models ZFC) {ω ν P} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω ν) (power : M.IsPowerSetOf P ν) :
    ∃ μ, M.IsCardinalOf I μ P ∧ M.mem ν μ ∧ Ca_count_bound_d I ω μ := by
  have Z := ZFC.models_zf_l C
  obtain_dep ⟨μ,cm,eq⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨⟨i,inj⟩,ne⟩ := ZF.cardinalLess_powerSet Z I power
  obtain_dep ⟨_,rev⟩ := eq.symm Z I
  have le := ZF.exists_compositionInjection Z I inj rev.1
  exact ⟨μ,⟨cm,eq⟩,(inf.1.eq_or_mem_of_cardinalLessOrEqual Z I cm le).resolve_left
    (fun e => ne (e.symm ▸ eq)),ZF.count_power_l I Z hw inf power eq⟩

end YesMetaZFC.SetTheory
