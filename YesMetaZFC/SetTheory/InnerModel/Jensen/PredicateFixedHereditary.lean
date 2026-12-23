import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceFactor

/-! # 带谓词有界初等图固定可编号的传递集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f g i x y a A V t h D u B T U κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (map : Spred_s0map_d I c R e S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy map tx ty

/-- 固定 κ 及以下各点时，内部可由 κ 编号的传递集逐点不动。
只需在源层中限制同一个编号，故不要求在背景模型中作任意可数选择。 -/
theoremₛ Spred_s0map_d.fixed_container_l (lev : Ra_level_d A X)
    (kk : Rd_entry_d κ κ j) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (tr : M.TransitiveSet T) (tt : M.mem T X) (fx : M.mem f X) (inj : Co_inj0_d T κ f) :
    Rd_entry_d T T j ∧ ∀ t, M.mem t T → Rd_entry_d t t j := by
  haveₛ⟨a,oa,lx⟩ := lev
  have kx := map.inject.1.input_mem_of_pairMember kk
  have all t (ht : M.mem t T) : Rd_entry_d t t j := by
    obtainₛ D,read := ⟪x ∈ T | ¬ rd_entry0_sat_l(x,x,j)⟫ via₀ k
    apply Classical.byContradiction
    intro miss
    haveₛ⟨x,xd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨t,(read _).mpr ⟨ht,miss⟩⟩
    haveₛ⟨xt,no⟩ := (read _).mp xd
    have xx := tx _ tt _ xt
    haveₛ⟨g,gx,idx⟩ := ja_restrict_injection_l Z oa lx fx xx kx ((co_inj0_iff_l k).mp inj) (tr _ xt)
    haveₛ⟨y,_,xy⟩ := map.inject.1.2.2 _ xx
    have old u (ux : M.mem u x) : Rd_entry_d u u j :=
      Classical.byContradiction fun bad => min u ((read _).mpr ⟨tr _ xt _ ux,bad⟩) ux
    have eq := map.fixed_small_l k sx sy tx ty kk fix xy gx ((co_inj0_iff_l k).mpr idx) old
    exact no (eq.symm ▸ xy)
  haveₛ⟨U,_,tu⟩ := map.inject.1.2.2 _ tt
  have eq := map.fixed_small_l k sx sy tx ty kk fix tu fx inj all
  exact ⟨eq.symm ▸ tu,all⟩

/-- 源谓词本身是源模型中的集合时，共尾图的目标谓词恰好是该集合的像。 -/
theoremₛ Spred_s0map_d.predicate_image_l (cl : Ra_closed_d A X)
    (co : Ra_cofinal_d Y j) (by' : M.MemberSubset B Y) (ax : M.mem A X) :
    Rd_entry_d A B j := by
  haveₛ⟨D,_,ad⟩ := map.inject.1.2.2 _ ax
  have fin := map.fin_map_l k sx sy tx ty
  have eq : B = D := by
    apply Z.1.eq_of_same_members
    intro y
    refine (fin.trace_iff_l Z cl co by' y).trans ⟨?_,fun h => ⟨A,D,fun _ a => a,ad,h⟩⟩
    rintro ⟨U,V,sub,uv,yv⟩
    exact (map.subset_l I k sx sy tx ty uv ad).mp sub _ yv
  exact eq.symm ▸ ad

end YesMetaZFC.SetTheory.InnerModel
