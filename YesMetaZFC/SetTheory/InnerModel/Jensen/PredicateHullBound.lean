import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullPrograms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProjectum

/-! # 截到旧高度的规范 Skolem 壳

旧集合 D 作为种子时，将所有程序同时存入一个更早的层，得到壳内低序数的共同界。
若种子只是旧层的子集，则仍能逐份取名，足以在第零行理论完整时解释全壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (same : ∀ y, M.mem y X → (M.mem y A ↔ M.mem y B))
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (seed : ∀ y, M.mem y T ↔ M.mem y D ∨ y = p) (hull : Ra_sw_hull_d k ω A X L T H)
include hw oa lx hs same og ord seed hull

theoremₛ Ra_sw_hull_d.names_l (cu : Rd_closed_d U) (du : M.MemberSubset D U)
    (wu : M.MemberSubset ω U) (ux : M.MemberSubset U X) (yh : M.mem y H) :
    ∃ w, M.mem w U ∧ Rnm_name_d k X B p w y := by
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,uniq⟩ :=
    hull.defined_l Z hw oa lx hs same og ord seed cu du wu ux yh
  have amen := ja_value_closed_l K oa (ja_value_congr_l K oa lx same)
  have px := hull.2.1.1 p (hull.1 p ((seed p).mpr (.inr rfl)))
  exact rnm_program_name_l Z hw oa lx hs amen cu wu (fun _ h => h) ux px
    (hull.2.1.1 _ yh) ha iw mw fn uniq

theoremₛ Ra_sw_hull_d.bounded_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d V ν U)
    (ux : M.MemberSubset U X) (du : M.mem D U) (small : Rnm_small_d k ω c X p U ν) :
    ∃ b, M.mem b ν ∧ ∀ y, M.mem y ν → M.mem y H → M.mem y b := by
  obtain_dep ⟨δ,dn,Y,ly,dy⟩ := (ja_limit_l K lim lu D).mp du
  have yu := ja_value_mem_l K dn ly lu
  obtain_dep ⟨b,bn,bound⟩ := small Y yu
  refine ⟨b,bn,?_⟩
  intro y yn yh
  have yx : M.MemberSubset Y X := fun z h => ux _ (ja_value_trans_l K lu _ yu z h)
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,uniq⟩ :=
    hull.defined_l Z hw oa lx hs same og ord seed (ja_value_closed_l K (lim.1.mem dn) ly).1
      (ja_value_trans_l K ly D dy) (ja_nat_subset_l Z hw ly dy) yx yh
  exact bound y yn a n F r i m s ha iw mw fn uniq

end YesMetaZFC.SetTheory.InnerModel
