import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMatrix

/-! # 代表函数族的逐点真值集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X A δ Y B j T G H f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Dj_stock_d.trace_l {P : M.Domain → Prop} (pool : Dj_stock_d κ A G P)
    (ct : P T) (at' : M.MemberSubset A T)
    {n} (h : Fin n → M.Domain) (hg : ∀ t, M.mem (h t) G)
    {φ} (d : φ.IsDelta0) (c : φ.FreeClosed) :
    ∃ S, P S ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ Dj_point_d h φ i := by
  let ρ : Env M (n+1) := ⟨Fin.cases T h, fun _ => κ⟩
  obtain_dep ⟨ψ, read⟩ := dj_point_schema_l k φ d c
  obtain_dep ⟨S, cs, sep⟩ := pool.sep pool.index ψ ρ
    (Fin.cases ct (fun t => ((pool.read _).mp (hg t)).2))
  exact ⟨S, cs, fun i => (sep i).trans (and_congr_right fun _ =>
    read ρ i (fun t x ix => at' x (((pool.read _).mp (hg t)).1.bound_l ix).2))⟩

end YesMetaZFC.SetTheory.InnerModel
