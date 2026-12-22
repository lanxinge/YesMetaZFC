import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCollapsedDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 由坍塌选择反射旧集合上的 Σ₁ 分离

在看不到短 club 时，对包含全部实参的见证壳作传递坍塌。
等高情形被低序数的共同界排除。由此把任意旧域上的 Σ₁ 截面收回旧层。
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

theoremₛ rw_fixed_l (L₀ : M.Models KPi) (tr : M.TransitiveSet T)
    (th : M.MemberSubset T H) (tv : M.TransitiveSet V)
    (iso : Mc_iso_d H V F) (inv : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) :
    ∀ x, M.mem x T → Rd_entry_d x x j := by
  intro x xt
  obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (th _ xt)
  have eq := mc_fixed_transitive_l L₀ tr th xt (iso.toMc_map_d.canonical_l L₀ tv xy)
  exact (inv x x).mpr (eq.symm ▸ xy)

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (big : Ra_power_cut_d A ν U κ α X)
    (cut : Ra_power_cut_d A ν U κ β Y)
    (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
    (nu : M.mem N U) (kn' : M.mem κ N) (py : M.mem p Y)
    (cond : Rw_cond_d k ω X N Y B c p)
include hw lim lu ht kn num big cut hs cl nu kn' py cond

theoremₛ Rw_cond_d.separation_l (du : M.mem D U) (defW : Ra_s1_subset_d I ω c Y D W) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ M.mem W U := by
  have uy := ja_value_mono_l K cut.above lu cut.level
  have ux := ja_value_mono_l K big.above lu big.level
  have ty := ja_value_trans_l K cut.level
  obtain_dep ⟨a,n,Q,r,b,s,u,i,ha,bw,fn,uy',iw,read⟩ := defW
  have sy := rd_finite_seq_mem_l Z hw cl.1 uy' bw fn
  obtain_dep ⟨w,wy,ps⟩ := cl.1.pair_l k py sy
  obtain_dep ⟨z,zy,wu⟩ := cl.1.pair_l k wy uy'
  obtain_dep ⟨_,T,_,tu,⟨_,_,lt,_⟩,nt,dt⟩ := ja_layer_pair_l Z lim lu ht nu du
  have tr := ja_value_trans_l K lt
  rcases cut.witness_hull_l Z hw lim lu ht kn num hs cl tu zy with club |
      ⟨H,l,ln,hy,th,_,zh,wh,ch,wit,bound⟩
  · exact .inl club
  have h := Rnm_witnesses_d.internal_l Z hw hs cut.ordinal cut.level cl hy wh ch wit
  obtain ⟨wh',uh⟩ := h.pair_l Z hw hs ty zh wu
  obtain ⟨ph,sh⟩ := h.pair_l Z hw hs ty wh' ps
  obtain_dep ⟨V,C,F,j,e,S,tv,iso,bij,inv,_,alt,src,emb⟩ :=
    cond.collapse_l Z hw ty hs h (fun x h => th _ (tr _ nt x h)) ph
  have fix := rw_fixed_l K tr th tv iso inv
  rcases alt with ⟨vx,cx⟩ | ⟨rfl,rfl⟩
  · have pin x (xd : M.mem x D) := fix x (tr D dt x xd)
    have dv : M.MemberSubset D V := fun x xd => emb.inject.1.input_mem_of_pairMember (pin x xd)
    have wx := emb.collect_native_l Z hw big.ordinal big.level tv src vx cx (ux D du) dv hs bij
      cut.ordinal cut.level cl h pin ha iw uh sh read
    obtain_dep ⟨E,f,_,te,de,fu,inj⟩ := ja_container_l Z hw lim lu ht kn num du
    exact .inr (big.subset_l Z lim.1 lu ((ht κ).mp kn).1 fu inj wx
      (fun x xw => te D de _ ((read x).mp xw).1))
  · have small : Ra_local_size_d κ ν V := by
      intro a h
      obtain_dep ⟨g,gu,inj⟩ := num a h
      exact ⟨g,uy _ gu,inj⟩
    have kt := tr _ nt _ kn'
    have ll := (emb.s0_l I).fixed_segment_l k src hs tv ty (fix κ kt)
      (fun x h => fix x (tr _ kt x h)) lim.1 (fun x h => uy _ ((ht x).mp h).1) small l ln
    exact (KP.mem_irrefl_d k l (bound l ln (bij.1.1.output_mem_of_pairMember ll))).elim

theoremₛ Rw_cond_d.lower_l (proj : Ra_pr1_d k ω c Y σ) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ M.MemberSubset ν σ := by
  rcases KP.ordinal_trichotomy_l k lim.1 proj.1 with eq | lt | gt
  · exact .inr (eq ▸ fun _ h => h)
  · exact .inr (proj.1.transitive ν lt)
  obtain_dep ⟨W,out,defW⟩ := proj.2.1
  rcases cond.separation_l Z hw lim lu ht kn num big cut hs cl nu kn' py ((ht σ).mp gt).1 defW with c | wu
  · exact .inl c
  · exact (out (ja_value_mono_l K cut.above lu cut.level _ wu)).elim

end YesMetaZFC.SetTheory.InnerModel
