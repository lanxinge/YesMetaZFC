import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEvaluationImage

/-! # 两张有界图在同一有限列上的一致性

只需在列中实际出现的值上一致。允许两图移动坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {j₀ L' P₀ f' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.tuple_across_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cl : Rd_closed_d X)
    (left : Ra_delta_map_d k X Y j) (right : Ra_delta_map_d k X' Y' j')
    (tx' : M.TransitiveSet X') (cl' : Rd_closed_d X')
    (nw : M.mem n ω) (fn : Fn0_d n V f) (fx' : M.mem f X') (fg : Rd_entry_d f g j)
    (agree : ∀ ⦃i x y⦄, Rd_entry_d i x f → Rd_entry_d x y j → Rd_entry_d x y j') :
    Rd_entry_d f g j' := by
  have fx := left.inject.1.input_mem_of_pairMember fg
  haveₛ⟨h,_,fh⟩ := right.inject.1.2.2 _ fx'
  haveₛ⟨_,gg⟩ := left.finite_image_l via []
  haveₛ⟨_,hh⟩ := right.finite_image_l Z hw tx' cl' nw fn fh
  have eq : h = g := by
    apply hh.ext_l Z.1 gg
    intro i hi
    haveₛ⟨x,_,ix⟩ := fn.2.1 _ hi
    haveₛ⟨y,_,xy⟩ := left.inject.1.2.2 _ (rd_entry_transitive_l tx fx ix).2
    have iw := hw.transitive k n nw i hi
    have ix' := cl.naturals_l Z hw fx i iw
    refine ⟨y,?_,?_⟩
    · transferₛ from ix via right.delta using [right.natural_l Z hw tx' iw (cl'.naturals_l Z hw fx' i iw),agree ix xy,fh,rd_entry0_delta_l]
        reading rd_entry0_sat_l
    · transferₛ from ix via left.delta using [left.natural_l Z hw tx iw ix',xy,fg,rd_entry0_delta_l]
        reading rd_entry0_sat_l
  exact eq ▸ fh

theoremₛ Ra_delta_map_d.tuple_agree_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cl : Rd_closed_d X)
    (left : Ra_delta_map_d k X Y j) (right : Ra_delta_map_d k X Y j')
    (nw : M.mem n ω) (fn : Fn0_d n V f) (fg : Rd_entry_d f g j)
    (agree : ∀ ⦃i x y⦄, Rd_entry_d i x f → Rd_entry_d x y j → Rd_entry_d x y j') :
    Rd_entry_d f g j' :=
  left.tuple_across_l Z hw tx cl right tx cl nw fn (left.inject.1.input_mem_of_pairMember fg) fg agree

end YesMetaZFC.SetTheory.InnerModel
