import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawRankSource

/-! # 类型像的同一扩展器证书

继续分支和回答分支共用秩段、扩展器、超幂及三个实际像。
此处只编码这些共同数据，具体子类型或游戏回答由调用处保留。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate Ti_image_native_d / ti_image_m (ω κ δ τ U D u X K R L F c d Y T j κ' U' D' u') in M
    using hKP, hKP.1, (kp_pair_l hKP) satisfies ti_image_fields_read_l :=
  ⟪v_sigma_sat_l(δ, X) ∧ ep_source_sat_l(ω, κ, K, X, R) ∧
    L ∈ δ ∧ κ ∈ L ∧ τ ∈ L ∧ Ex_quality_fields_d(ω, κ, L, X, F) ∧
    Smem_d(c, X, R) ∧ Smem_d(d, Y, T) ∧
    it_ultra_sat_l(ω, κ, L, F, c, d, j) ∧ wd_crit_sat_l(X, j, κ, κ') ∧
    L ⊆ κ' ∧ Formula.satisfies_isLimitOrdinal_iff(κ') ∧
    esp_entry(U, U', j) ∧ esp_entry(D, D', j) ∧ esp_entry(u, u', j)⟫

variable (hKP : M.Models KP)
local_alias "I" => kp_pair_l hKP

theoremₛ ti_image_sat_l {s} (ρ : Env M s) (ω κ δ τ U D u X K R L F c d Y T j κ' U' D' u' : Term s) :
    Formula.satisfies ρ (ti_image_m ω κ δ τ U D u X K R L F c d Y T j κ' U' D' u') ↔
    V_d I (δ.eval ρ) (X.eval ρ) ∧ Ep_source_d (kp_pair_l hKP) (ω.eval ρ) (κ.eval ρ) (K.eval ρ) (X.eval ρ) (R.eval ρ) ∧
    M.mem (L.eval ρ) (δ.eval ρ) ∧ M.mem (κ.eval ρ) (L.eval ρ) ∧ M.mem (τ.eval ρ) (L.eval ρ) ∧
    It_local_d I (ω.eval ρ) (X.eval ρ) (R.eval ρ) (κ.eval ρ) (L.eval ρ) (F.eval ρ) ∧
    Sc_inaccessible_d (ω.eval ρ) (X.eval ρ) (L.eval ρ) ∧
    Ex_strength_d (kp_pair_l hKP) (ω.eval ρ) (κ.eval ρ) (L.eval ρ) (X.eval ρ) (F.eval ρ) ∧
    Smem_d I (c.eval ρ) (X.eval ρ) (R.eval ρ) ∧ Smem_d I (d.eval ρ) (Y.eval ρ) (T.eval ρ) ∧
    It_ultra_d (kp_pair_l hKP) (ω.eval ρ) (κ.eval ρ) (L.eval ρ) (F.eval ρ) (c.eval ρ) (d.eval ρ) (j.eval ρ) ∧
    Wd_crit_d I (X.eval ρ) (j.eval ρ) (κ.eval ρ) (κ'.eval ρ) ∧
    M.MemberSubset (L.eval ρ) (κ'.eval ρ) ∧ M.IsLimitOrdinal (κ'.eval ρ) ∧
    Rd_entry_d (U.eval ρ) (U'.eval ρ) (j.eval ρ) ∧ Rd_entry_d (D.eval ρ) (D'.eval ρ) (j.eval ρ) ∧
    Rd_entry_d (u.eval ρ) (u'.eval ρ) (j.eval ρ) := by
  rw [ti_image_fields_read_l hKP]
  unfold Ti_image_native_d
  constructor
  · rintro ⟨rank, source, hL, hk, ht, quality, rest⟩
    obtain_dep ⟨loc, card, strong⟩ := ((ex_quality_read_l hKP hKP.1 ρ ω κ L X F).symm.trans
      (ex_quality_sat_l hKP ρ ω κ L X F source)).mp quality
    exact_pack ⟨rank, source, hL, hk, ht, loc, card, strong, rest⟩
  · rintro ⟨rank, source, hL, hk, ht, loc, card, strong, rest⟩
    exact_pack ⟨rank, source, hL, hk, ht, ((ex_quality_read_l hKP hKP.1 ρ ω κ L X F).symm.trans
      (ex_quality_sat_l hKP ρ ω κ L X F source)).mpr ⟨loc, card, strong⟩, rest⟩

end YesMetaZFC.SetTheory.LargeCardinal
