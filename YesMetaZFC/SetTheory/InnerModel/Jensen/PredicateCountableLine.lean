import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableImage

/-! # 源内可数列按项取像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N)
    (wn : M.mem ω N) (map : Ra_delta_map_d k N W σ)
    (fn : M.mem f N)
include hw tn wn map fn

theoremₛ Ra_delta_map_d.line_l (vw : Rd_entry_d V U σ) (ff : Fn0_d ω V f) :
    ∃ g, Rd_entry_d f g σ ∧ Fn0_d ω U g ∧
      ∀ i x y, Rd_entry_d i x f → Rd_entry_d i y g → Rd_entry_d x y σ := by
  have vn := map.inject.1.input_mem_of_pairMember vw
  haveₛ⟨g,_,fg⟩ := map.inject.1.2.2 f fn
  have gg : Fn0_d ω U g := by
    transferₛ from ff via map.delta using [map.omega_l k Z hw wn,vw,fg,fn0_delta_l] reading fn0_sat_l
  refine ⟨g,fg,gg,fun i x y ix iy => ?_⟩
  obtain ⟨iw,xv⟩ := ff.bound_l ix
  haveₛ⟨v,_,xv'⟩ := map.inject.1.2.2 x (tn _ vn _ xv)
  haveₛ ii := map.natural_l via [tn _ wn _ iw]
  have iv : Rd_entry_d i v g := by
    transferₛ from ix via map.delta using [ii,xv',fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  chaseₛ

theoremₛ Ra_delta_map_d.fixed_line_l (vw ff)
    (fixed : ∀ i x, Rd_entry_d i x f → Rd_entry_d x x σ) : Rd_entry_d f f σ := by
  haveₛ⟨g,fg,gg,row⟩ := map.line_l via []
  have eq : f = g := by
    refine ff.ext_l Z.1 gg fun i iw => ?_
    haveₛ⟨x,_,ix⟩ := ff.2.1 i iw
    haveₛ⟨y,_,iy⟩ := gg.2.1 i iw
    exact ⟨x,ix,map.inject.1.1.2 _ _ _ (row _ _ _ ix iy) (fixed _ _ ix) ▸ iy⟩
  exact eq.symm ▸ fg

end YesMetaZFC.SetTheory.InnerModel
