import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 交换方块中的谓词截面

只需左侧纵图成员共尾。将待截取的集合放入一个传递像界，
在界内把谓词换成真实集合，最后转移普通的交集公式。
因此有限基保持也适用于另外加上的可截取谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {S' ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.trace_square_l (lx : Ra_level_d L X) (cl : Ra_closed_d A X)
    (top : Ra_fin_map_d k X A Y B π) (left : Ra_fin_map_d k X A U P j) (co : Ra_cofinal_d U j)
    (right : Ra_fin_map_d k Y B V Q j') (bottom : Ra_delta_map_d k U V τ)
    (sq : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j' → Rd_entry_d u v τ) :
    Ra_fin_map_d k U P V Q τ := by
  refine ⟨bottom.inject,?_,?_,?_,?_⟩
  · intro x y u v xu yv
    transferₛ via bottom.delta using [xu,yv] reading Formula.satisfies_mem_iff
  · intro x u xu tr
    transferₛ from tr via bottom.delta using [xu] reading Formula.satisfies_isTransitive_iff
  · intro x y u v xu yv cut
    have xx := bottom.inject.1.input_mem_of_pairMember xu
    obtain_dep ⟨D,E,de,_,te,all⟩ := left.cover_l Z lx co [x] (by simpa using xx) ⟨x,xx⟩
    have dx := left.inject.1.input_mem_of_pairMember de
    obtain_dep ⟨R,cap⟩ := ra_cut_exists_l k A D
    have rx := cl.2 D dx R cap
    obtain_dep ⟨D',_,dd⟩ := top.inject.1.2.2 D dx
    obtain_dep ⟨R',_,rr⟩ := top.inject.1.2.2 R rx
    obtain_dep ⟨S,_,rs⟩ := left.inject.1.2.2 R rx
    obtain_dep ⟨E',_,de'⟩ := right.inject.1.2.2 D' (top.inject.1.output_mem_of_pairMember dd)
    obtain_dep ⟨S',_,rs'⟩ := right.inject.1.2.2 R' (top.inject.1.output_mem_of_pairMember rr)
    have ee := sq _ _ _ _ dd de de'
    have ss := sq _ _ _ _ rr rs rs'
    have old := left.cut de rs cap
    have new := right.cut de' rs' (top.cut dd rr cap)
    have sub := te x (all x (by simp))
    have low : Ra_cut_d S x y := by
      refine ra_cut_iff_l.mpr fun t => (ra_cut_iff_l.mp cut t).trans (and_congr_right fun h => ?_)
      exact ⟨old.2 t (sub t h),fun ts => (old.1 t ts).2⟩
    have high : Ra_cut_d S' u v := by
      transferₛ from low via bottom.delta using [ss,xu,yv,ra_cut_delta_l] reading ra_cut_sat_l
    have bound : M.MemberSubset u E' := by
      transferₛ from sub via bottom.delta using [xu,ee] reading Formula.satisfies_subset_iff
    exact ra_cut_iff_l.mpr fun t => (ra_cut_iff_l.mp high t).trans (and_congr_right fun h =>
      ⟨fun ts => (new.1 t ts).2,new.2 t (bound t h)⟩)
  · intro r x y z w u v a b xu yv za wb val
    transferₛ from val via bottom.delta using [xu,yv,za,wb,k,rd_graph_delta_l,rd_graph_closed_l]
      reading rd_graph_sat_l

end YesMetaZFC.SetTheory.InnerModel
