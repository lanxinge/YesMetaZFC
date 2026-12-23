import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeCommonInput

/-! # 任意参数约定下合并查询的共同证明
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j x y a b A n z h H D q p u v w α χ m : M.Domain}
variable {B σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ)
include Z hw oa lx ht hs cl layer

/-- 两种参数约定共用相同的分表运算。只须在各自的语言中能指定
给定自然数对应的查询列，所查的表仍是一份真实的低级理论。 -/
theoremₛ Rg_level_d.queries_l {L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_closed_d X L)
    (split : ∀ v j, M.mem v X → M.mem j ω → Rth_label_d X j v →
      L (n := 2) (fun z => Rg_part_d ω X v (z 0) (z 1))) :
    Rdf_closed_d X (fun {_} => Rdf_query_d X D σ L) := by
  refine ⟨fun h => h.congr_l,fun h => h.rename_l rules,?_,fun h => h.ex_l rules⟩
  intro m Φ Ψ a b
  have tr := ja_value_trans_l K lx
  haveₛ⟨z,zx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx zx).1
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  have sx : M.MemberSubset σ X := fun _ h => tx _ (layer.theory.unfold_l.2.1.sub_l ot _ h)
  haveₛ⟨H,plot⟩ := rth_plot_l Z ω c X θ n
  haveₛ⟨v,j,vx,jw,label,read⟩ := plot.reader_l Z hw ot tx oa lx hs cl layer.theory
  have part := split v j vx jw label
  haveₛ⟨χ,hχ,left⟩ := a
  haveₛ⟨ψ,hψ,right⟩ := b
  refine ⟨_,rules.conj (rules.fragment_l hχ part) (rules.fragment_l hψ part),fun w inside => ?_⟩
  refine (and_congr (left w inside) (right w inside)).trans ?_
  constructor
  · rintro ⟨⟨x,ix,p⟩,y,iy,q⟩
    haveₛ⟨u,ok,ux,uy⟩ := layer.join_l Z hw ot tx oa lx plot read ix iy
    exact ⟨u,ok,⟨x,ix.mem_l Z cl.1 sx,ux,p⟩,y,iy.mem_l Z cl.1 sx,uy,q⟩
  rintro ⟨u,ok,⟨x,_,ux,p⟩,y,_,uy,q⟩
  exact ⟨⟨x,ux.sound_l Z hw ot tr plot read layer.theory ok,p⟩,
    y,uy.sound_l Z hw ot tr plot read layer.theory ok,q⟩

end YesMetaZFC.SetTheory.InnerModel
