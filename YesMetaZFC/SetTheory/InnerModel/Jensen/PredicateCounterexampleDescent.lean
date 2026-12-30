import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramMarker
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramCarry

/-! # 保持同一缺失子集的严格下降

在所有可解释给定缺失子集的层中，允许改变解释谓词。
每个候选都保留原层在当前高度以下的序数子集，并对一批固定的旧种子满足凝聚选择。
若真第一投射不低于旧高度，就在该投射处构造更早的候选，或者直接得到短 club。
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

variable (l : M.Models KP) in
set_predicate Rwc_stage_d / rwc_stage_m (A X ν β Y θ) in M using l,l.1 :=
  ⟪KP.ord0_sat_l(β) ∧ Ja_value_d(A,β,Y) ∧ Ra_height_d(θ,Y) ∧ ν ∈ θ ∧
    ∀ r ∈ θ, ∀ P ∈ X, P ⊆ r → P ∈ Y⟫

variable (l : M.Models KP) in
set_predicate Rwc_bad_d / rwc_bad_m (ω A X B' c' N κ W ν β) in M using l,l.1 :=
  ⟪∃ Y θ B c R g, Rwc_stage_d(A,X,ν,β,Y,θ) ∧ Rwc_model_d(ω,X,N,κ,W,Y,B,c,R) ∧
    Rwc_marker_d(Y,A,B) ∧ Rwc_transfer_d(ω,X,X,B',c',Y,B,c,g)⟫

/-- 若所选种子未落在投射层，则有可能因为生成失败而停止下降。
该投射层仍然覆盖整个旧层。 -/
structure Rwc_ungenerated_d (l : M.Models KP) (ω A N U ν β Y B σ γ V : M.Domain) : Prop where
  large : M.MemberSubset ν σ
  lower : M.mem γ β
  limit : M.IsLimitOrdinal γ
  level : Ja_value_d A γ V
  height : Ra_height_d σ V
  cover : M.MemberSubset U V
  seed : ¬ M.MemberSubset N V
  missing : ¬ ∃ s, M.mem s Y ∧ Rnm_hull_d l Y B s V Y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (big : Ra_power_cut_d A ν U κ α X) (wu : ¬ M.mem W U)
    (support : Ra_acceptable_d k A α ∨ ∃ i, M.mem i ν ∧ M.IsSetRelationOn I A i)
    (ba : M.MemberSubset β α) (stage : Rwc_stage_d A X ν β Y θ)
include big lim lu ht stage

omit big in
include Z in
theoremₛ Rwc_stage_d.includes_l : M.mem U Y :=
  Ra_layer_d.mem_l Z (show Ra_layer_d A ν U from ⟨ν,lim.1,lu,ht⟩)
    ⟨β,stage.1,stage.2.1,stage.2.2.1⟩ stage.2.2.2.1

include Z ba hw in
theoremₛ Rwc_stage_d.cut_l : Ra_power_cut_d A ν U κ β Y := by
  have uy := ja_value_trans_l K stage.2.1 U (stage.includes_l Z lim lu ht)
  have nb := ja_index_le_of_ordinals_l Z hw lim.1 stage.1 lu stage.2.1 (fun x h _ => uy x h)
  exact ⟨stage.1,nb,stage.2.1,fun E ey => big.old E (ja_value_mono_l K ba stage.2.1 big.level E ey)⟩

include hw kn num wu support ba

theoremₛ Rwc_model_d.descend_l (model : Rwc_model_d k ω X N κ W Y B c R)
    (mark : Rwc_marker_d Y A B) (lift : Rwc_transfer_d k ω X X B' c' Y B c g)
    (ns : M.MemberSubset ν σ) (proj : Ra_pr1_d k ω c Y σ) (st : M.mem σ θ) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
      (∃ γ, M.mem γ β ∧ Rwc_bad_d k ω A X B' c' N κ W ν γ) ∨
      ∃ γ V, Rwc_ungenerated_d k ω A N U ν β Y B σ γ V := by
  obtain ⟨hs,cl,defW,p,py,cond⟩ := model
  have ⟨ob,ly,height,_,old⟩ := stage
  have sy := ((height σ).mp st).1
  haveₛ card := proj.card_l via []
  haveₛ⟨μ,mn,_,_,lm,_⟩ := Ra_local_size_d.cardinal_l Z hw lim.1 lu lim (fun i h => ((ht _).mp h).1) kn num
  have wn := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lm.1
    (ra_limit_omega_l Z hw lm) lim.1.transitive mn
  haveₛ⟨γ,V,gb,lg,lv,hv⟩ := card.level_l Z hw ob ly (ns _ wn)
  have vy := ja_value_mem_l K gb lv ly
  have sub := ja_value_trans_l K ly _ vy
  have uv := Ra_layer_d.mono_l Z hw (show Ra_layer_d A ν U from ⟨ν,lim.1,lu,ht⟩)
    ⟨γ,lg.1,lv,hv⟩ ns
  have cv := (ja_value_closed_l K lg.1 lv).1
  have kv := uv _ ((ht _).mp kn).1
  have wv := ja_nat_subset_l Z hw lv kv
  have power : ∀ r, M.mem r σ → ∀ T, M.mem T Y → M.MemberSubset T r → M.mem T V :=
    by
      intro r rs T ty sub'
      rcases support with acc | ⟨i,inn,rel⟩
      · have ay : Ra_acceptable_d k A β := fun j jb => acc j (ba _ jb)
        exact card.subset_l Z hw ob ly gb lg lv hv ay ((hv _).mp rs).1 ty sub'
      exact card.relation_power_l Z hw ob ly lg.1 lv hv (ns _ inn) rel rs ty sub'
  haveₛ⟨δ,L,od,ord⟩ := ja_order_rep_l Z ob ly
  have sx := ja_value_mono_l K ba ly big.level _ sy
  by_cases exists' : ∃ t, M.mem t Y ∧ Rnm_hull_d k Y B t V Y
  case neg =>
    refine .inr (.inr ⟨γ,V,ns,gb,lg,lv,hv,uv,?_,exists'⟩)
    intro nv
    haveₛ⟨s,sz,gen,_⟩ := cond.least_generator_l Z hw ob ly hs cl proj od ord
      big.ordinal big.level py (ja_value_trans_l K lv) cv wv sub nv (.inr mark) sx
      (fun x h => ((hv _).mp h).1) (old σ st)
    exact exists' ⟨s,sz,gen⟩
  obtain ⟨t,ty,generated⟩ := exists'
  haveₛ⟨s,sz,gen,first⟩ := generated.first_l Z od ord ty
  haveₛ⟨E,e,S,diag,ce,dst⟩ := proj.diagram_l Z hw ob ly hs cl lg lv hv sub power sz
  have names y (hy : M.mem y Y) := ((gen y).mp hy).2
  have def' := diag.subset_l Z (ja_value_trans_l K lv) dst cv sub hs names hw
    (ja_value_trans_l K ly) (ja_value_trans_l K lv _ kv) defW
  rcases KP.ordinal_trichotomy_l k lim.1 proj.1 with eq | lt | gt
  · have vu := Ra_layer_d.mono_l Z hw (show Ra_layer_d A σ V from ⟨γ,lg.1,lv,hv⟩)
      ⟨ν,lim.1,lu,ht⟩ (fun _ h => eq.symm ▸ h)
    obtain rfl := Z.1.eq_of_same_members V U fun x => ⟨vu x,uv x⟩
    exact .inl (fillₛ def'.club_l via [])
  · haveₛ⟨f,up⟩ := diag.transfer_l Z hw ob ly hs (ja_value_trans_l K lv) cv vy sz dst cl mark gen
      big.ordinal big.level proj lg lv hv od ord first
    haveₛ⟨q,qv,cap⟩ := up.cond_l py cond
    have here : Rwc_model_d k ω X N κ W V E e S := ⟨dst,ce,def',q,qv,cap⟩
    haveₛ⟨G,d,T,next,keep,ext⟩ := diag.repack_l Z hw big.ordinal big.level lg lv
      (ja_value_trans_l K lv _ kv) sub mark here
    haveₛ⟨h,same⟩ := ext.transfer_l Z
    haveₛ⟨_,lower⟩ := up.compose_l Z same
    haveₛ⟨r,all⟩ := lift.compose_l Z lower
    exact .inr (.inl ⟨γ,gb,V,σ,G,d,T,r,⟨lg.1,lv,hv,lt,fun r h T tx tr =>
      power r h T (old r ((height _).mpr ⟨sub _ ((hv _).mp h).1,proj.1.mem h⟩) _ tx tr) tr⟩,
      next,keep,all⟩)
  · exact (KP.mem_irrefl_d k σ (ns _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
