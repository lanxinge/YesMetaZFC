import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairExistence
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSolidity

/-! # 由逐位见证和末界以下各表识别最早缺失对
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R P i x a b A n t h D u α B Q U W ρ σ : M.Domain}
variable {θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若在 P 中某一位变小，沿该位的坚实性见证读表。
若已经读完 P，余下的有限多个参数和候选末界一起被 a 中某个序数严格盖住。 -/
theoremₛ Rmp_valid_d.first_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D σ) (bound : M.MemberSubset ρ θ)
    (ok : Rmp_valid_d k ω ρ P a) (lim : M.IsLimitOrdinal a) (miss : ¬ Rp_data_d D a P h)
    (solid : Rp_solid_d D P h)
    (earlier : ∀ b, M.mem b a → M.MemberSubset ω b → Rp_data_d D b P h) :
    Rmp_first_d k ω ρ D h P a := by
  refine ⟨ok,miss,fun Q b valid lt => ?_⟩
  have fp := ok.1.1.1
  have fq := valid.1.1.1
  have ob := valid.1.2.1
  rcases lt with high | ⟨pq,ba,low⟩
  · exact solid.earlier_l Z hw oa lx ht hs wx lev fp (fun _ u => bound _ (ok.1.1.2.1 _ u))
      fq (fun _ u => bound _ (valid.1.1.2.1 _ u)) ob high
  obtainₛ W,part := ⟪x ∈ Q | x ∉ P⟫
  have small : M.MemberSubset W a := fun _ t => low _ ((part _).mp t).1 ((part _).mp t).2
  have fin := ZF.finite_subset_l I Z fq (show M.MemberSubset W Q from fun _ h => ((part _).mp h).1)
  obtainₛ U,ins := ⟪W ∪ {b}⟫
  haveₛ⟨i,ia,cap,_⟩ := rp_support_bound_l Z hw lim (ZF.finite_insert_l I Z hw fin ins)
    (fun _ u => ((ins _).mp u).elim (small _) (fun e => e.symm ▸ ba))
  have bi := (lim.1.mem ia).transitive _ (cap _ ((ins b).mpr (.inr rfl)))
  have hit := earlier i ia (fun _ t => bi _ (valid.2 _ t))
  have join x : M.mem x Q ↔ M.mem x P ∨ M.mem x W := by
    rw [part]
    exact ⟨fun h => (Classical.em (M.mem x P)).elim Or.inl (fun no => .inr ⟨h,no⟩),
      fun h => h.elim (pq x) And.left⟩
  have full := hit.finite_l Z hw oa lx ht hs wx lev fin
    (fun _ t => cap _ ((ins _).mpr (.inl t))) join
  exact full.restrict_l Z hw oa lx ht wx lev ob bi

end YesMetaZFC.SetTheory.InnerModel
