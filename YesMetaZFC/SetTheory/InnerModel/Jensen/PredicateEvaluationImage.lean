import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite

/-! # 有界图下的单值性与有限列

单值性只需检查图中两对的坐标。有限列的定义域不动，
值域可以移动，也不要求包含全部可能值的参数属于源。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {j₀ L' P₀ f' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}

set_predicate Ra_unival_d / ra_unival_m (f) in M :=
  ⟪∀ p ∈ f, ∀ s ∈ p, ∀ x ∈ s, ∀ t ∈ p, ∀ y ∈ t, kpair0_sat_l(p,x,y) →
    ∀ q ∈ f, ∀ r ∈ q, ∀ z ∈ r, kpair0_sat_l(q,x,z) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

theoremₛ ra_unival_delta_l {n} (f : Term n) : (ra_unival_m f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) (.atom ..))))))))))

theoremₛ ra_unival_iff_l :
    Ra_unival_d f ↔ ∀ ⦃x y z⦄, Rd_entry_d x y f → Rd_entry_d x z f → y = z := by
  constructor
  · rintro yes x y z ⟨p,tag,pf⟩ ⟨q,key,qf⟩
    obtain_dep ⟨s,sp,xs⟩ := (kpair_union_l M tag x).mpr (.inl rfl)
    balance [yes] via [(kpair_union_l M tag y).mpr (.inr rfl), (kpair_union_l M key z).mpr (.inr rfl)]
  · exact fun h p pf _ _ _ _ _ _ _ _ tag q qf _ _ _ _ key => h ⟨p,tag,pf⟩ ⟨q,key,qf⟩

theoremₛ Ra_delta_map_d.unival_l (k : M.Models KP) (map : Ra_delta_map_d k X Y j)
    (ff : Rd_entry_d f g j) (single : Ra_unival_d f) : Ra_unival_d g := by
  transferₛ from single via map.delta using [ff,ra_unival_delta_l] reading ra_unival_sat_l

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cl : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j)
include hw tx cl map

theoremₛ Ra_delta_map_d.finite_image_l (nw : M.mem n ω) (fn : Fn0_d n U f) (fg : Rd_entry_d f g j) :
    ∃ V, Fn0_d n V g := by
  have fx := map.inject.1.input_mem_of_pairMember fg
  have nn := map.natural_l Z hw tx nw (cl.naturals_l Z hw fx _ nw)
  obtain_dep ⟨R,rx,ran⟩ := cl.exists_l k .range fx fx fx
  obtain_dep ⟨V,_,rv⟩ := map.inject.1.2.2 R rx
  have fr := fn.retarget_l (C := R) fun x y xy => (ran y).mpr ⟨x,xy⟩
  refine ⟨V,?_⟩
  transferₛ from fr via map.delta using [nn,rv,fg,fn0_delta_l] reading fn0_sat_l

theoremₛ Ra_delta_map_d.fixed_tuple_l (ax : M.mem a X) (fixed : ∀ x, M.mem x U → Rd_entry_d x x j)
    (nw : M.mem n ω) (fn : Fn0_d n U f) : Rd_entry_d f f j := by
  have sub : M.MemberSubset U X := fun _ h => map.inject.1.input_mem_of_pairMember (fixed _ h)
  have fx := rd_finite_seq_mem_l Z hw cl ax nw ((fn0_function_l k fn).mono_target_l I sub)
  obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fx
  obtain_dep ⟨_,gg⟩ := map.finite_image_l Z hw tx cl nw fn fg
  have eq : f = g := by
    apply fn.ext_l Z.1 gg
    intro i hi
    obtain_dep ⟨x,xu,ix⟩ := fn.2.1 _ hi
    have iw := hw.transitive k n nw i hi
    have ii := map.natural_l Z hw tx iw (cl.naturals_l Z hw fx _ iw)
    refine ⟨x,ix,?_⟩
    transferₛ from ix via map.delta using [ii,fixed _ xu,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact eq.symm ▸ fg

end YesMetaZFC.SetTheory.InnerModel
