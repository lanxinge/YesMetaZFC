import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 共尾因子中的小枚举和旧幂集

低层的枚举沿共尾图前送。反过来，一旦高图在低层上等于共尾低图，
把任一新子集的像放进低图给出的成员界，即可反射回旧层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {d₀ V₀ X₀ : M.Domain}

set_predicate Ra_onto_part_d / ra_onto_part_m (d T f) in M :=
  ⟪∀ x ∈ T, ∃ i ∈ d, rd_entry0_sat_l(i,x,f)⟫

theoremₛ ra_onto_part_delta_l {n} (d T f : Term n) : (ra_onto_part_m d T f).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

theoremₛ Ra_enumerable_d.image_l (map : Ra_delta_map_d k X Y j) (co : Ra_cofinal_d Y j)
    (dx : Rd_entry_d d θ j) (sz : Ra_enumerable_d d X) : Ra_enumerable_d θ Y := by
  intro y yy
  obtain_dep ⟨x,z,xz,yz⟩ := co y yy
  obtain_dep ⟨T,f,tx,tr,xt,fx,fn,onto⟩ := sz x (map.inject.1.input_mem_of_pairMember xz)
  obtain_dep ⟨U,uy,tu⟩ := map.inject.1.2.2 T tx
  obtain_dep ⟨g,gy,fg⟩ := map.inject.1.2.2 f fx
  have ut : M.TransitiveSet U := by
    transferₛ from tr via map.delta using [tu] reading Formula.satisfies_isTransitive_iff
  have zu : M.mem z U := by
    transferₛ from xt via map.delta using [xz,tu] reading Formula.satisfies_mem_iff
  have all : Ra_onto_part_d d T f := fun t ht => (onto _ ht).imp fun i e => ⟨(fn.bound_l e).1,e⟩
  have new : Ra_onto_part_d θ U g := by
    transferₛ from all via map.delta using [dx,tu,fg,ra_onto_part_delta_l] reading ra_onto_part_sat_l
  refine ⟨U,g,uy,ut,ut _ zu _ yz,gy,?_,fun u h => (new u h).imp fun _ p => p.2⟩
  transferₛ from fn via map.delta using [dx,tu,fg,fn0_delta_l] reading fn0_sat_l

theoremₛ Ra_agree_d.pull_l (tr : M.TransitiveSet V₀) (small : Ra_enumerable_d d₀ V₀)
    (low : Ra_delta_map_d k V₀ V g) (co : Ra_cofinal_d V g) (dd : Rd_entry_d d₀ d g)
    (map : Ra_delta_map_d k X₀ X j) (res : M.IsRestrictionOf I g j V₀)
    (agree : Ra_agree_d d V X) : Ra_agree_d d₀ V₀ X₀ := by
  have lift {x y} (xy : Rd_entry_d x y g) := ((res.2 x y).mp xy).2
  refine ⟨low.inject.1.input_mem_of_pairMember dd,?_,small,?_⟩
  · intro x xv
    obtain_dep ⟨y,_,xy⟩ := low.inject.1.2.2 x xv
    exact map.inject.1.input_mem_of_pairMember (lift xy)
  · intro x xx xd
    obtain_dep ⟨y,yx,xy⟩ := map.inject.1.2.2 x xx
    have yd : M.MemberSubset y d := by
      transferₛ from xd via map.delta using [xy,lift dd] reading Formula.satisfies_subset_iff
    obtain_dep ⟨u,v,uv,yv⟩ := co y (agree.power y yx yd)
    apply tr u (low.inject.1.input_mem_of_pairMember uv)
    transferₛ from yv via map.delta using [xy,lift uv] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.InnerModel
