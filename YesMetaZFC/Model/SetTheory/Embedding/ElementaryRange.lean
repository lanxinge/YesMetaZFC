import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Embedding.SubstructureImage

/-! # 内部初等嵌入的像是内部初等子结构

把嵌入改读为到实际值域的双射。逆图和原嵌入的复合逐点固定这个像。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ Smap_d.range_l (Z : M.Models ZF) {ω a X R b Y S f A} (hw : M.IsOmega ω)
    (src : Smdl_d I a X R) (dst : Smdl_d I b Y S) (h : Smap_d I ω a b X Y f)
    (ran : M.IsRangeOf I A f) :
    ∃ c T, Ssub_d I b c Y S A T ∧ Selem_d I ω b c := by
  have sub : M.MemberSubset A Y := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    h.1.1.output_mem_of_pairMember xy
  have inj := h.1.1
  have into {x y} (xy : M.PairMember I x y f) := (ran y).mpr ⟨x,xy⟩
  have bij : M.IsSetBijectionFromTo I f X A :=
    ⟨⟨⟨inj.1,inj.2.1,fun x hx => (inj.2.2 x hx).imp fun _ hy => ⟨into hy.2,hy.2⟩⟩,h.1.2⟩,fun y ya =>
      ((ran y).mp ya).imp fun _ xy => ⟨inj.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨x,xx⟩ := src.2.1
  obtain_dep ⟨y,_,xy⟩ := inj.2.2 x xx
  obtain_dep ⟨c,T,inc⟩ := smdl_substructure_l I Z dst sub ⟨y,into xy⟩
  obtainₛ g,gb,inv := ⟪invₛ(f)⟫ via bij
  have rev := smap_of_iso_l I Z hw inc.target src gb (by
    intro u v p q up vq
    have pu := (inv u p).mp up
    have qv := (inv v q).mp vq
    exact (inc.relation u v).trans ((and_iff_right (into pu)).trans
      ((and_iff_right (into qv)).trans (h.relation_l I Z hw src dst pu qv).symm)))
  obtain_dep ⟨j,map,read⟩ := smap_comp_l I Z rev h
  refine ⟨c,T,inc,map.inclusion_selem_l I inc ?_⟩
  intro u v uv
  obtain_dep ⟨_,p,up,pv⟩ := (read u v).mp uv
  exact inj.1.2 p u v ((inv u p).mp up) pv

end YesMetaZFC.SetTheory.Internal
