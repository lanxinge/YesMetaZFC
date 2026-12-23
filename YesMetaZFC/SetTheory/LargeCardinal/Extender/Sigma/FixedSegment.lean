import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SmallSets
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowPart

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRangeFixed

/-! # 同名因子固定像上确界以下的子集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P i x y a b δ n z h H D F q : M.Domain}
variable {u v w E B J L Q U W G σ Y₀ j₀ ν θ δ' G₀ J₀ K R₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
    (low : Ew_raw_d ω d L X X F G₀ R₀) (col : Wc_map_d G₀ R₀ Y₀ J₀)
    (fac : Eu_factor_d k X W Y₀ J₀ j₀ Y J j f) (top : Ru_top_d k ω c X θ d n E σ kind)
include act low col fac top

/-- 两个商在逐点像上确界以下的每个序数及其幂集上一致。
同时得到因子图对这些子集的逐点固定性。 -/
theoremₛ Eu_factor_d.powers_l (img : Ra_image_union_d j σ ν) :
    (∀ i, M.mem i ν → Rd_entry_d i i f) ∧
    ∀ i, M.mem i ν → ∀ D, M.MemberSubset D i →
      (M.mem D Y₀ ↔ M.mem D Y) ∧ (M.mem D Y → Rd_entry_d D D f) := by
  haveₛ⟨_,_,oa,lx,_⟩ := act.quot.order
  haveₛ⟨z,zx⟩ := act.quot.source.model.1.2.1
  have os := top.layer.theory.unfold_l.2.1.ordinal_l (top.height.nonempty_limit_l Z oa lx zx).1
  have tr := ja_value_trans_l K lx
  have ty := act.quot.collapse.transitive
  have od {δ δ'} (ds : M.mem δ σ) (dd : Rd_entry_d δ δ' j) :=
    ((act.elementary.s0_l I).ordinal_l k act.quot.source.model act.quot.target tr ty dd).mp (os.mem ds)
  have preimage {δ δ' z} (ds : M.mem δ σ) (dd : Rd_entry_d δ δ' j) (zy : M.mem z Y)
      (sub : M.MemberSubset z δ') : ∃ x, Rd_entry_d x z f := by
    haveₛ⟨_,_,_,lb,lv,height,vx⟩ := top.layer.initial
    haveₛ⟨q,nq,qz⟩ := act.small_name_l Z top lb lv height vx ((height _).mp ds).1 dd zy sub
    haveₛ⟨x,_,qx⟩ := col.function.2.1 q ((low.node q).mpr nq)
    exact ⟨x,(fac.names _ _).mpr ⟨q,qx,qz⟩⟩
  have tn : M.TransitiveSet ν := by
    intro i h a ai
    haveₛ⟨δ,ds,u,du,iu⟩ := (img i).mp h
    exact (img a).mpr ⟨δ,ds,u,du,(od ds du).transitive _ iu _ ai⟩
  have fixed := fac.map.fixed_range_l Z col.transitive tn (fun i h => by
    haveₛ⟨δ,ds,u,du,iu⟩ := (img i).mp h
    exact preimage ds du (ty _ (act.elementary.inject.1.output_mem_of_pairMember du) _ iu)
      ((od ds du).transitive _ iu))
  refine ⟨fixed,fun i h D sub => ?_⟩
  have ii := fixed _ h
  have same {x y} (xy : Rd_entry_d x y f) (xi : M.MemberSubset x i) (yi : M.MemberSubset y i) : x = y := by
    have mem z (zi : M.mem z i) : M.mem z x ↔ M.mem z y := by
      have zz := fixed _ (tn _ h _ zi)
      transferₛ via fac.map.delta using [zz,xy] reading Formula.satisfies_mem_iff
    exact Z.1.eq_of_same_members _ _ fun z =>
      ⟨fun a => (mem z (xi z a)).mp a, fun a => (mem z (yi z a)).mpr a⟩
  have lift (dy : M.mem D Y) : Rd_entry_d D D f := by
    haveₛ⟨_,ds,_,du,iu⟩ := (img i).mp h
    haveₛ⟨x,xd⟩ := preimage ds du dy (fun _ a => (od ds du).transitive _ iu _ (sub _ a))
    have xi : M.MemberSubset x i := by
      transferₛ from sub via fac.map.delta using [xd,ii] reading Formula.satisfies_subset_iff
    exact same xd xi sub ▸ xd
  refine ⟨⟨fun dy => ?_,fun dy => fac.map.inject.1.input_mem_of_pairMember (lift dy)⟩,lift⟩
  haveₛ⟨y,yy,dy'⟩ := fac.map.inject.1.2.2 _ dy
  have yi : M.MemberSubset y i := by
    transferₛ from sub via fac.map.delta using [dy',ii] reading Formula.satisfies_subset_iff
  exact (same dy' sub yi).symm ▸ yy

end YesMetaZFC.SetTheory.LargeCardinal
