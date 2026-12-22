import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMinimumHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberClub

/-! # 有界关系谓词的可逼近性

在顶层能被 κ 编号的闭点处，首次增加 κ 子集的宏后继给出短 club。
闭点的选择与短 club 的余终数无关。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ja_relation_approach_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (ly : Ja_value_d A θ Y)
    (kt : M.mem κ θ) (it : M.mem i θ) (rel : M.IsSetRelationOn I A i) :
    ∃ Γ, Oc_club_d θ Γ ∧ ∀ γ, M.mem γ Γ → M.mem κ γ ∧ (Ra_number_d κ Y γ →
      ∃ U C, Ja_value_d A γ U ∧ Ra_approach_d k κ γ U C) := by
  obtain_dep ⟨D,cd,read⟩ := ja_first_power_club_l Z hw wt reg ly kt
  obtain_dep ⟨E,ce,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal it
  obtain_dep ⟨H,ch,both⟩ := oc_inter_club_l I Z hw wt reg cd ce
  obtain_dep ⟨T,ct,tk⟩ := oc_tail_club_l k reg.isLimitOrdinal kt
  obtain_dep ⟨Γ,cg,incl⟩ := oc_inter_club_l I Z hw wt reg ch ct
  refine ⟨Γ,cg,?_⟩
  intro γ gg
  obtain ⟨gh,gt⟩ := (incl γ).mp gg
  obtain ⟨gd,ge⟩ := (both γ).mp gh
  have kg := ((tk γ).mp gt).2
  refine ⟨kg,fun num => ?_⟩
  obtain_dep ⟨_,lim,U,lu,ht,small,_,_,_,_,first⟩ := read γ gd num
  obtain_dep ⟨C,short⟩ := first.club_l Z hw lim lu ht kg small ((tail γ).mp ge).2 rel
  exact ⟨U,C,lu,short⟩

end YesMetaZFC.SetTheory.InnerModel
