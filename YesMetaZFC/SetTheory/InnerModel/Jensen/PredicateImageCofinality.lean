import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! # 极限指标的像之并保持共尾度

π 在 b 上的限制是 sup π[b] 中一条严格递增的共尾序列。
此结论允许 b 正好是源高度，也允许 π 在 b 不连续。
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

theoremₛ Ra_image_union_d.cofinality_l (map : Ra_delta_map_d k V W j)
    (lb : M.IsLimitOrdinal b) (bv : M.MemberSubset b V)
    (lr : M.IsLimitOrdinal ρ) (sup : Ra_image_union_d j b ρ) (δ : M.Domain) :
    M.IsCofinality I δ b ↔ M.IsCofinality I δ ρ := by
  obtainₛ g,res := ⟪j ↾ b⟫ using I
  have fn := res.isSetFunctionFromTo map.inject.1 bv
  obtainₛ D,ran := ⟪ranₛ(g)⟫ via fn
  have inc {i x t y} (ix : Rd_entry_d i x j) (ty : Rd_entry_d t y j) (it : M.mem i t) : M.mem x y := by
    transferₛ from it via map.delta using [ix,ty] reading Formula.satisfies_mem_iff
  have bound i (ib : M.mem i b) x (ix : Rd_entry_d i x g) : M.mem x ρ := by
    obtain_dep ⟨t,tb,it⟩ := lb.2.2 i ib
    obtain_dep ⟨y,_,ty⟩ := map.inject.1.2.2 t (bv _ tb)
    exact (sup x).mpr ⟨t,tb,y,ty,inc ((res.2 i x).mp ix).2 ty it⟩
  have values : M.IsOrdinalValuedSequence I g b :=
    ⟨⟨lb.1,fn.1,fn.2.1⟩,fun i ib x ix => lr.1.mem (bound i ib x ix)⟩
  have cof : M.IsCofinalNondecreasingOrdinalSequence I g b ρ := by
    refine ⟨lr,⟨values,?_⟩,⟨lr.1,values,D,ran,?_⟩,bound⟩
    · exact fun i _ t _ it x y ix ty =>
        .inr (inc ((res.2 i x).mp ix).2 ((res.2 t y).mp ty).2 it)
    · intro z
      constructor
      · intro zr
        obtain_dep ⟨i,ib,x,ix,zx⟩ := (sup z).mp zr
        exact ⟨x,(ran x).mpr ⟨i,(res.2 i x).mpr ⟨ib,ix⟩⟩,zx⟩
      · rintro ⟨x,xd,zx⟩
        obtain_dep ⟨i,ix⟩ := (ran x).mp xd
        exact lr.1.transitive x (bound i (fn.input_mem_of_pairMember ix) x ix) z zx
  constructor
  · intro h
    obtain_dep ⟨u,c⟩ := ZF.cofinality_exists_l I Z lr
    exact (cof.cofinality_eq_lengthCofinality Z I h c).symm ▸ c
  · intro h
    obtain_dep ⟨u,c⟩ := ZF.cofinality_exists_l I Z lb
    exact cof.cofinality_eq_lengthCofinality Z I c h ▸ c

end YesMetaZFC.SetTheory.InnerModel
