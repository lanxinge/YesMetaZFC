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

include Z in
/-- 把可能为后继序数的编号界扩大到同一基数以下的极限序数。 -/
theoremₛ Ra_card_d.limit_bound_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (kt : M.mem κ θ)
    (card : Ra_card_d θ Y) (num : Ra_local_size_d κ θ Y) :
    ∃ r, M.mem ω r ∧ M.mem r θ ∧ M.IsLimitOrdinal r ∧ Ra_local_size_d r θ Y := by
  haveₛ⟨_,U,_,lim,lu,ht⟩ := card.level_l Z hw oa ly wt
  have ku := ((ht κ).mp kt).1
  haveₛ⟨r,T,rt,_,⟨_,ot,lt,pt⟩,tt,wu⟩ := ja_layer_pair_l Z lim lu ht ku ((ht _).mp wt).1
  have lr := pt.nonempty_limit_l Z ot lt tt
  have kr := lr.1.transitive κ ((pt κ).mpr ⟨tt,card.2.1.mem kt⟩)
  have wide : Ra_local_size_d r θ Y := by
    intro i it
    haveₛ⟨f,fy,inj⟩ := num i it
    exact ⟨f,fy,(co_inj0_iff_l k).mpr
      ⟨fn0_function_l k (inj.1.mono_target_l kr),((co_inj0_iff_l k).mp inj).2⟩⟩
  exact ⟨r,(pt _).mpr ⟨wu,hw.isOrdinal k⟩,rt,lr,wide⟩

theoremₛ Ra_card_d.numbered_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (kt : M.mem κ θ)
    (card : Ra_card_d θ Y) (num : Ra_local_size_d κ θ Y) (acc : Ra_acceptable_d k A α) :
    M.mem θ α ∧ M.IsLimitOrdinal θ ∧ ∃ X, Ja_value_d A θ X ∧ Ra_height_d θ X ∧
      Ra_local_size_d κ θ X ∧ Ra_agree_d κ X Y := by
  haveₛ⟨r,_,rt,lr,wide⟩ := card.limit_bound_l Z hw wt oa ly kt num
  haveₛ⟨ta,lt,X,lx,hx,_,_⟩ := card.successor_level_l via []
  haveₛ local' := card.local_size_l via [ly, lx, kt]
  haveₛ cut := card.agree_l via [ly, lx, kt]
  balance [cut.agree_l]

end YesMetaZFC.SetTheory.InnerModel
