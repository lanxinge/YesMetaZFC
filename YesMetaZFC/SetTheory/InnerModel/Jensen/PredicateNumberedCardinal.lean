import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 任意编号界之上的内部后继

前驱 κ 可以是后继序数。在 θ 以下取一个大于 κ 的极限高度 r。
已有的 κ 编号也给出 r 编号，先据此算准宏层号，再收回原来的 κ 编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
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

theoremₛ Ra_card_d.numbered_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (kt : M.mem κ θ)
    (card : Ra_card_d θ Y) (num : Ra_local_size_d κ θ Y) (acc : Ra_acceptable_d k A α) :
    M.mem θ α ∧ M.IsLimitOrdinal θ ∧ ∃ X, Ja_value_d A θ X ∧ Ra_height_d θ X ∧
      Ra_local_size_d κ θ X ∧ Ra_agree_d κ X Y := by
  obtain_dep ⟨_,U,_,lim,lu,ht⟩ := card.level_l Z hw oa ly wt
  have ku := ((ht κ).mp kt).1
  obtain_dep ⟨r,T,rt,_,⟨_,ot,lt,pt⟩,tt,_⟩ := ja_layer_pair_l Z lim lu ht ku ku
  have lr := pt.nonempty_limit_l Z ot lt tt
  have kr := lr.1.transitive κ ((pt κ).mpr ⟨tt,card.2.1.mem kt⟩)
  have wide : Ra_local_size_d r θ Y := by
    intro i it
    obtain_dep ⟨f,fy,inj⟩ := num i it
    exact ⟨f,fy,(co_inj0_iff_l k).mpr
      ⟨fn0_function_l k (inj.1.mono_target_l kr),((co_inj0_iff_l k).mp inj).2⟩⟩
  obtain_dep ⟨ta,lt,X,lx,hx,_,_⟩ := card.successor_level_l Z hw lr oa ly rt wide acc
  have local' := card.local_size_l Z hw oa ly ta lt lx hx acc kt num
  have cut := card.agree_l Z oa ly ta lx hx acc kt
  exact ⟨ta,lt,X,lx,hx,local',cut.agree_l Z hw lt lx hx kt local'⟩

end YesMetaZFC.SetTheory.InnerModel
