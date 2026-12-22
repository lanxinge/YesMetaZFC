import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead

/-! # 在实际活动步上同时取得生成性、临界点和全部测度测试

所属节点与树前驱可以不同。只在这条边的临界点重定两边的有限列空间。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ It_active_d.edge_l (owner : Ep_source_d I ω ω K U T) (parent : Ep_source_d I ω ω K' X R)
    (mu : Smem_d I b U T) (mx : Smem_d I c X R) (my : Smem_d I e Y S)
    (ty : M.TransitiveSet Y) (payload : It_payload_d p d L F) (active : It_active_d Z ω b c e j p) :
    Eg_edge_d k ω X Y j d L F := by
  obtain_dep ⟨loc,agree,ultra⟩ := active.read_l Z owner parent mu mx my ty payload
  have od := (loc.ordinals_l k owner.transitive owner.code).1
  have ⟨_,dx,_,_,pre⟩ := (it_local_mem_l I owner.code).mp loc
  simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_,first⟩ := owner.rebase_l dx (od.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive mu owner.theory dx od)
  obtain_dep ⟨_,second⟩ := agree.subset_l.alphabet_l Z first parent od
  exact ultra.edge_l CM second first (fun n D A hn hd sub => (agree n D A hn hd sub).symm) loc mx my

end YesMetaZFC.SetTheory.LargeCardinal
