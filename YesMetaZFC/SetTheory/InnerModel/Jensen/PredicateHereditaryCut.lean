import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor

/-! # 在任意较高的基数层内识别内部后继层

以 κ 以上的一个层内基数 γ 为界，取第一处不能编号的序数 θ。
在 J_γ 内只检查某个传递容器是否可单射到 κ，恰好选出整个 J_θ。
当 θ = γ 时证书仍在同一层内，无需把 θ 作为参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

set_predicate Ra_hered_d / ra_hered_m (κ E x) in M using (Extensional M) :=
  ⟪∃ T ∈ E, Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧ ∃ f ∈ E, Co_inj0_d(T,κ,f)⟫

theoremₛ Ra_card_d.hereditary_cut_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal a) (ly : Ja_value_d A a Y) (acc : Ra_acceptable_d k A a)
    (kg : M.mem κ γ) (card : Ra_card_d γ Y) (le : Ja_value_d A γ E) (ey : M.MemberSubset E Y) :
    ∃ θ W, M.mem κ θ ∧ M.MemberSubset θ γ ∧ Ra_card_d θ Y ∧ Ra_local_size_d κ θ Y ∧
      M.IsLimitOrdinal θ ∧ Ja_value_d A θ W ∧ Ra_height_d θ W ∧ Ra_agree_d κ W Y ∧
      M.MemberSubset W E ∧ ∀ x, M.mem x W ↔ Ra_hered_d κ E x := by
  have ky := ja_value_trans_l K ly γ card.1 κ kg
  obtain_dep ⟨θ,kt,tg,ct,small⟩ :=
    ja_internal_next_l Z oa ly lk.1 ky card.2.1 card.1 (card.2.2 κ kg)
  obtain_dep ⟨_,lim,W,lw,ht,low,cut⟩ := ct.successor_level_l Z hw lk oa ly kt small acc
  have we := ja_value_mono_l K tg lw le
  refine ⟨θ,W,kt,tg,ct,small,lim,lw,ht,cut.agree_l Z hw lim lw ht kt low,we,fun x => ?_⟩
  constructor
  · intro xw
    obtain_dep ⟨T,f,tw,tr,xt,fw,num⟩ := ja_container_l Z hw lim lw ht kt low xw
    exact ⟨T,we _ tw,tr,xt,f,we _ fw,(co_inj0_iff_l k).mpr num⟩
  · rintro ⟨T,te,tr,xt,f,fe,num⟩
    exact (cut.hereditary_l Z hw lk lim lw ht kt low).mpr
      ⟨T,ey _ te,tr,xt,f,ey _ fe,(co_inj0_iff_l k).mp num⟩

end YesMetaZFC.SetTheory.InnerModel
