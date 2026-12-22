import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 壳内部认为可数的传递集逐点固定

单射和传递集都在源中。用像单射的自然数值逐点寻找原像，
再用隶属坍塌的唯一性。这里没有假设壳对可数列封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
private set_predicate Rh_fiber_d / rh_fiber_m (T f i) in M :=
  ⟪∃ x ∈ T, rd_entry0_sat_l(x,i,f)⟫

private theoremₛ rh_fiber_delta_l {l} (T f i : Term l) : (rh_fiber_m T f i).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.internal_fixed_l (hw : M.IsOmega ω) (tn : M.TransitiveSet N)
    (wn : M.mem ω N) (map : Ra_delta_map_d k N W σ) (sn : M.mem S N)
    (tr : M.TransitiveSet S) (fn : M.mem f N) (inj : Co_inj0_d S ω f) :
    Rd_entry_d S S σ ∧ ∀ x, M.mem x S → Rd_entry_d x x σ := by
  obtain_dep ⟨T,_,st⟩ := map.inject.1.2.2 S sn
  obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fn
  have tt : M.TransitiveSet T := by
    transferₛ from tr via map.delta using [st] reading Formula.satisfies_isTransitive_iff
  have gi : Co_inj0_d T ω g := by
    transferₛ from inj via map.delta using [st,map.omega_l k Z hw wn,fg,co_inj0_delta_l] reading co_inj0_sat_l
  have rel x y u v (xu : Rd_entry_d x u σ) (yv : Rd_entry_d y v σ) : M.mem x y ↔ M.mem u v := by
    transferₛ via map.delta using [xu,yv] reading Formula.satisfies_mem_iff
  have pre y (yt : M.mem y T) : ∃ x, Rd_entry_d x y σ := by
    obtain_dep ⟨i,iw,yi⟩ := gi.1.2.1 y yt
    have ii := map.natural_l Z hw tn iw (tn _ wn _ iw)
    have hit : Rh_fiber_d T g i := ⟨y,yt,yi⟩
    have back : Rh_fiber_d S f i := by
      transferₛ from hit via map.delta using [st,fg,ii,rh_fiber_delta_l] reading rh_fiber_sat_l
    obtain_dep ⟨x,xs,xi⟩ := back
    obtain_dep ⟨z,_,xz⟩ := map.inject.1.2.2 x (tn _ sn _ xs)
    have zi : Rd_entry_d z i g := by
      transferₛ from xi via map.delta using [xz,ii,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
    exact ⟨x,((co_inj0_iff_l k).mp gi).2 z y i zi yi ▸ xz⟩
  have fixed := (mem_embedding_fixed_l Z tn map.inject rel tt pre).2
  have eq : S = T := by
    refine Z.1.eq_of_same_members S T fun x => ⟨fun xs => ?_,fun xt => (rel _ _ _ _ (fixed _ xt) st).mpr xt⟩
    obtain_dep ⟨y,_,xy⟩ := map.inject.1.2.2 x (tn _ sn _ xs)
    have yt := (rel _ _ _ _ xy st).mp xs
    exact (map.inject.2 x y y xy (fixed _ yt)).symm ▸ yt
  subst T
  exact ⟨st,fixed⟩

end YesMetaZFC.SetTheory.InnerModel
