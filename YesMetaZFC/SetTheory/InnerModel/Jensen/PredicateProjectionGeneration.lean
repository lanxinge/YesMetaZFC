import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeClosure
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamePreimage

/-! # 在真低投射处生成整个解释结构

将最先缺失的 Σ₁ 子集的实参和凝聚所需的参数一起放入一个单值名字壳。
若其坍塌可在原层 X 中计算，就能收回缺失子集。若坍塌等于当前结构，
将高参数拉回即可得到全体对象的名字。此处不要求逆图本身是恒等图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rw_cond_d.generate_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
    (cond : Rw_cond_d k ω X N Y B c p) (py : M.mem p Y)
    (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (wv : M.MemberSubset ω V)
    (vy : M.MemberSubset V Y) (nv : M.MemberSubset N V) (av : M.mem A V)
    (dx : M.mem D X) (dv : M.MemberSubset D V)
    (defW : Ra_s1_subset_d I ω c Y D W) (out : ¬ M.mem W X) :
    ∃ s, M.mem s Y ∧ Rnm_hull_d k Y B s V Y := by
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨a,n,Q,r,b,v,u,i,ha,bw,fn,uy,iw,read⟩ := defW
  have vv := rd_finite_seq_mem_l Z hw cl.1 uy bw fn
  obtain_dep ⟨w,wy,pv⟩ := cl.1.pair_l k py vv
  obtain_dep ⟨t,ty',wu⟩ := cl.1.pair_l k wy uy
  obtain_dep ⟨H,hull⟩ := rnm_hull_l Z Y B t V
  have vh := hull.seed_l cv vy
  have h := hull.internal_l Z hw ob ly hs cl cv wv vy av ty'
  have th := hull.param_l Z hw ob ly hs cl cv wv vy ty'
  obtain ⟨wh,uh⟩ := h.pair_l Z hw hs ty th wu
  obtain ⟨ph,vh'⟩ := h.pair_l Z hw hs ty wh pv
  obtain_dep ⟨T,C,F,j,e,S,tr,iso,bij,inv,_,alt,src,emb⟩ :=
    cond.collapse_l Z hw ty hs h (fun _ x => vh _ (nv _ x)) ph
  have fix := rw_fixed_l K tv vh tr iso inv
  rcases alt with ⟨tx,cx⟩ | ⟨rfl,rfl⟩
  · have pin x (xd : M.mem x D) := fix x (dv _ xd)
    have dt : M.MemberSubset D T := fun x xd => emb.inject.1.input_mem_of_pairMember (pin x xd)
    exact (out (emb.collect_native_l Z hw oa lx tr src tx cx dx dt hs bij ob ly cl h pin ha iw uh vh' read)).elim
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs src
  obtain_dep ⟨s,sy,st⟩ := bij.2 _ th
  exact ⟨s,sy,hull.preimage_l Z tr hs emb st bij.1.1.2.2 (fun x xv => ⟨x,xv,fix x xv⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
