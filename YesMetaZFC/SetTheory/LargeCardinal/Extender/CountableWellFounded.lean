import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRealization
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportWellFounded

/-! # 可数闭壳导出的原始商良基

若有下降链，同时实现全部相邻边的测试。取链上名字在公共赋值下
的全部值，在其中取一个隶属极小元。下一条边使它还有更小的成员。
整个推理不使用商的坍塌图，也不假设代表函数属于壳。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cl : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ)
include hw tn tw cl wn emb dz
variable (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (ne : ∃ x, M.mem x d)
include closed lines ne

theoremₛ Ew_raw_d.wf_l (dc : Dc_d I ω) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (sub : M.MemberSubset π σ)
    (raw : Ew_raw_d ω d ζ X X F G R) : Wf_rel_d G R := by
  exact raw.wf_of_joint_l Z hw dc fun _ big =>
    ew_realize_l Z hw tn tw cl wn emb dz closed lines ne dc seq fam sub
      (ZF.exists_inclusionInjection Z I (fun _ h => h)) big

end YesMetaZFC.SetTheory.LargeCardinal
