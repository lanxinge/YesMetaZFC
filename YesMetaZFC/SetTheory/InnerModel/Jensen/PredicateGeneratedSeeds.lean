import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration
import YesMetaZFC.SetTheory.FinitaryHullCardinal
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 生成参数段的放宽和载体的基数界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X e S d g x A h H D p β E L T U ρ μ : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 所给的序数段可以扩大到载体的任意子集，同时允许更换载体外的谓词。 -/
theoremₛ Ra_generated_d.enlarge_l (h : Ra_generated_d k ω A X ρ p)
    (same : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x D))
    (sub : M.MemberSubset ρ d) (dx : M.MemberSubset d X) : Ra_generated_d k ω D X d p := by
  haveₛ⟨H,β,L,S,cut,ob,ord,ins,hull⟩ := h
  obtainₛ T,add := ⟪d ∪ {p}⟫
  refine ⟨H,β,L,T,?_,ob,ord,add,?_,hull.2.1,?_⟩
  · apply ra_cut_iff_l.mpr
    intro x
    exact (ra_cut_iff_l.mp cut x).trans (and_congr_right (same x))
  · intro x xt
    exact ((add x).mp xt).elim (dx x) (fun e => e.symm ▸ hull.1 p ((ins p).mpr (.inr rfl)))
  intro E te close
  exact hull.2.2 E (fun x xs => te x ((add x).mpr (((ins x).mp xs).imp (sub x) id))) close

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_generated_d.bound_l (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω μ) (g : Ra_generated_d k ω U X ρ p)
    (size : M.CardinalLessOrEqual I ρ μ) : M.CardinalLessOrEqual I X μ := by
  haveₛ⟨_, _, _, _, _, ob, order, add, hull⟩ := g
  haveₛ⟨_, _, _, _, fn, _, _, _, _, _, _, closed⟩ := hull.chain_l Z hw ob order
  exact fillₛ ZFC.fc_hull_bound_l via [inf.2, ZF.infinite_insert_l I Z hw inf size add]

end YesMetaZFC.SetTheory.InnerModel
