import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 极限基数下方的正则后继 -/

namespace YesMetaZFC.SetTheory.Definitional.Project.Formula
derive_free_closed isLimitCardinal
end YesMetaZFC.SetTheory.Definitional.Project.Formula

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω a μ δ γ : M.Domain}

/-- 源序数小于 γ 时，它的 Hartogs 数不超过 γ。 -/
theoremₛ Structure.IsHartogsNumber.le_card_l (Z : M.Models ZF) (n : M.IsHartogsNumber I δ μ)
    (card : M.IsCardinal I γ) (lt : M.mem μ γ) : M.MemberSubset δ γ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) n.1 card.1 with eq | lo | hi
  · exact eq ▸ fun _ h => h
  · exact card.1.transitive δ lo
  · exact (ZF.cardinal_not_le_member_l I Z card lt ((n.2 γ card.1).mp hi)).elim

theoremₛ Structure.IsLimitCardinal.hartogs_mem_l (Z) (lim : M.IsLimitCardinal I γ)
    (lt) (n) : M.mem δ γ := by
  obtain_dep ⟨r,rg,cr,mr⟩ := lim.2 μ lt
  exact KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) n.1 cr.1
    (n.le_card_l I Z cr mr) lim.1.1.transitive rg

/-- 极限基数 γ 以下的不可数正则后继无界。 -/
theoremₛ ZFC.limit_successor_l (C : M.Models ZFC) (hw : M.IsOmega ω)
    (lim : M.IsLimitCardinal I γ) (wg : M.mem ω γ) (ag : M.mem a γ) :
    ∃ μ δ, M.IsInfiniteCardinal I ω μ ∧ M.IsHartogsNumber I δ μ ∧
      M.mem δ γ ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ M.mem a δ := by
  let Z := models_zf_l C
  obtain_dep ⟨μ,mg,inf,am,_⟩ := ZF.common_cardinal_l I Z lim.1.1 wg ag wg
  obtain_dep ⟨δ,n⟩ := ZF.exists_hartogsNumber Z I μ
  exact ⟨μ,δ,inf,n,lim.hartogs_mem_l I Z mg n,(n.2 ω (hw.isOrdinal (ZF.modelsKP Z))).mpr inf.2,
    hartogs_regular_l I C hw inf n,(n.2 a (lim.1.1.mem ag)).mpr am⟩

end YesMetaZFC.SetTheory
