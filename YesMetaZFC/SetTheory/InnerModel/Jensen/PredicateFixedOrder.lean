import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageBoundedTheory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedValue
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedReadRelation

/-! # 从理论内部恢复第一次成功的次序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R g x y a A n h D q p α η B T ρ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D ρ)
    (prior : Rk_prev_d k ω c X θ D kind)
    (px : M.mem p X)
    (tab : Rth_positive_d k ω c X D ρ a p T)
include Z hw oa lx hs cl ht layer prior px tab

/-- 从 T 自己读出首次成功的严格次序。参数第二项 h 给出命名；
定义次序不要求每个名字都成功，也不对 T 假设任何现成的排序。 -/
theoremₛ Rth_positive_d.order_l (ar : M.mem a ρ) (wa : M.MemberSubset ω a)
    (key : KPair_d M p q h) (tx : M.mem T X) :
    ∃ C, M.mem C X ∧ ∀ x y, M.mem x T → M.mem y T →
      (Rd_entry_d x y C ↔ Rst_lt_d k ω hs D ρ kind h a p x y) := by
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := layer.initial
  haveₛ⟨au,ord⟩ := (hu _).mp ar
  have ax := ux _ au
  have name := rz_value_l Z (g := kind) hw oa lx hs px key
  have matrix := rz_ask_l Z hw oa lx hs cl px
  have test := prior.before_l Z hw oa lx hs cl ht layer px name matrix
  haveₛ⟨C,cx,read⟩ := test.relation_l Z hw oa lx hs px layer ar wa tx tab
  have seen {x} (xt : M.mem x T) (η : M.Domain) :
      Rst_seen_d k ω X D ρ (Rp_value_d k hs kind h) (Rz_ask_d k ω c X p) η x ↔
        Rst_true_d k ω hs D ρ kind h a p η x := by
    simp only [Rst_true_d,Rst_seen_d,Rk_success_d,rz_ask_iff_l Z hw ax ord (tab.scope_l Z hw xt)]
  refine ⟨C,cx,fun x y xt yt => (read x y (tab.scope_l Z hw xt) (tab.scope_l Z hw yt)).trans ?_⟩
  exact exists_congr fun η => and_congr Iff.rfl (and_congr (seen xt η) (not_congr (seen yt η)))

end YesMetaZFC.SetTheory.InnerModel
