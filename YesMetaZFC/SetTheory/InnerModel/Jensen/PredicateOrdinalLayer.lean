import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize

/-! # 按实际序数高度读取 Jensen 层

索引 a 的宏层的序数高度是 ω·a。保留层自己的序数截面，
即可在未证明 a 是乘法不动点时也按实际高度比较两层。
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

variable (l : M.Models KP) in
set_predicate Ra_layer_d / ra_layer_m (A θ X) in M using l :=
  ⟪∃ a, KP.ord0_sat_l(a) ∧ Ja_value_d(A,a,X) ∧ Ra_height_d(θ,X)⟫

include Z in
theoremₛ Ra_layer_d.mono_l (hw : M.IsOmega ω) (lo : Ra_layer_d A ξ X)
    (hi : Ra_layer_d A θ Y) (sub : M.MemberSubset ξ θ) : M.MemberSubset X Y := by
  haveₛ⟨a,oa,lx,hx⟩ := lo
  haveₛ⟨b,ob,ly,hy⟩ := hi
  exact ja_value_mono_l K (ja_index_le_of_ordinals_l Z hw oa ob lx ly fun t tx ot =>
    ((hy t).mp (sub t ((hx t).mpr ⟨tx,ot⟩))).1) lx ly

include Z in
/-- 实际高度与构造谓词已唯一确定一层。 -/
theoremₛ Ra_layer_d.unique_l (hw : M.IsOmega ω) (left : Ra_layer_d A θ X)
    (right : Ra_layer_d A θ Y) : X = Y :=
  Z.1.eq_of_same_members X Y fun x =>
    ⟨left.mono_l Z hw right (fun _ h => h) x,right.mono_l Z hw left (fun _ h => h) x⟩

include Z in
/-- 极限宏层中，两给定参数共同落在某个高度严格较低的完整层内。 -/
theoremₛ ja_layer_pair_l (lim : M.IsLimitOrdinal a) (lx : Ja_value_d A a X)
    (ht : Ra_height_d θ X) (xx : M.mem x X) (yx : M.mem y X) :
    ∃ ξ T, M.mem ξ θ ∧ M.mem T X ∧ Ra_layer_d A ξ T ∧ M.mem x T ∧ M.mem y T := by
  haveₛ⟨p,px,tag⟩ := (ja_value_closed_l K lim.1 lx).1.exists_l k .pair xx yx xx
  haveₛ⟨b,ba,T,lt,pt⟩ := (ja_limit_l K lim lx p).mp px
  have ob := lim.1.mem ba
  have tx := ja_value_mem_l K ba lt lx
  haveₛ⟨ξ,ix,part⟩ := ja_ordinal_part_l Z lim.1 lx tx
  have ht' : Ra_height_d ξ T := part
  have oi := (ht'.nonempty_limit_l Z ob lt pt).1
  have sub := ja_value_trans_l K lt p pt
  exact ⟨ξ,T,(ht ξ).mpr ⟨ix,oi⟩,tx,⟨b,ob,lt,ht'⟩,
    sub x ((tag x).mpr (.inl rfl)),sub y ((tag y).mpr (.inr rfl))⟩

include Z in
theoremₛ Ra_layer_d.mem_l (lo hi)
    (it : M.mem ξ θ) : M.mem X Y := by
  haveₛ⟨a,oa,lx,hx⟩ := lo
  haveₛ⟨b,ob,ly,hy⟩ := hi
  have bad (le : M.MemberSubset b a) : False :=
    KP.mem_irrefl_d k ξ ((hx ξ).mpr ⟨ja_value_mono_l K le ly lx _ ((hy ξ).mp it).1,((hy ξ).mp it).2⟩)
  rcases KP.ordinal_trichotomy_l k oa ob with eq | ab | ba
  · exact (bad (eq ▸ fun _ h => h)).elim
  · exact ja_value_mem_l K ab lx ly
  · exact (bad (oa.transitive b ba)).elim

end YesMetaZFC.SetTheory.InnerModel
