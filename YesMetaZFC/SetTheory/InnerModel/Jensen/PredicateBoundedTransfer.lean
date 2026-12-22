import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 有界初等图上整批函数测试的转移

把测试域作为额外实参，在公式外加一个有界全称量词。
目标的逐点断言因而涵盖新输入，无需逐点为它们取原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.each_l (map : Ra_delta_map_d k X W j) {l}
    {φ : Formula 1 (l+1)} (hd : φ.IsDelta0) (hc : φ.FreeClosed) (ρ η : Env M l)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) (ab : Rd_entry_d a b j) :
    (∀ t, M.mem t a → Formula.satisfies (ρ.push t) φ) ↔
      ∀ t, M.mem t b → Formula.satisfies (η.push t) φ := by
  let arg : Fin (l+1) → Term (l+2) := Fin.cases .newest (fun i => .bound i.succ.succ)
  let ψ : Formula 1 (l+1) := Formula.forallMem .newest (φ.bind arg)
  have cl : ψ.FreeClosed := (Formula.forallMem_freeClosed ..).mpr ⟨rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed arg (Fin.cases rfl (fun _ => rfl)) φ).mpr hc⟩
  have read (σ : Env M l) (P : M.Domain) :
      Formula.satisfies (σ.push P) ψ ↔ ∀ t, M.mem t P → Formula.satisfies (σ.push t) φ := by
    unfold ψ
    rw [Formula.satisfies_forallMem_iff]
    refine forall_congr' fun t => imp_congr Iff.rfl ?_
    rw [Formula.satisfies_bind]
    exact Formula.closed_env_l φ hc (funext (Fin.cases rfl (fun _ => rfl)))
  exact (read ρ a).symm.trans ((map.delta (φ := ψ) (.forallMem _ (hd.bind_l arg)) cl
    (ρ.push a) (η.push b) (Fin.cases ab par)).trans (read η b))

end YesMetaZFC.SetTheory.InnerModel
