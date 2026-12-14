import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreLocalStructure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation

/-! # 把传递底集压成一个小序数上的关系谓词

编号取自 K。谓词在以自身为谓词的 Jensen 并类中可以直接读回，
而坍塌唯一性使该类还原整个传递底集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ T i a R A x f P Y : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "L" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ja_relation_self_l (oa : M.IsOrdinal a) (rel : M.IsSetRelationOn I R a) :
    Ja_member_d R R := by
  obtain_dep ⟨b,B,ob,lev,ab⟩ := ja_member_ordinal_l Z R oa
  have cl := ja_value_closed_l L ob lev
  obtain_dep ⟨Q,qb,sq⟩ := ja_prod_l k cl.1 ab ab
  have sub : M.MemberSubset R Q := by
    intro p pr
    obtain_dep ⟨u,v,pair⟩ := rel.1 p pr
    obtain ⟨ua,va⟩ := rel.2 u v ⟨p,pair,pr⟩
    exact (sq p).mpr ⟨u,ua,v,va,pair⟩
  exact ⟨b,B,ob,lev,cl.2 Q qb R ⟨fun p pr => ⟨sub p pr,pr⟩,fun _ _ h => h⟩⟩

theoremₛ ja_relation_seed_l (oa rel) (code : Wc_map_d a R T f) (at' : M.mem A T)
    (hx : Dj_mouse_construct_d A x) : Ja_member_d R x := by
  let N := ja_model_l Z R
  let W := ja_model_zf_l Z R
  let e := (Subtype.val : N.Domain → M.Domain)
  have im := (ja_class_l Z R).inner_l
  obtain_dep ⟨u,ut⟩ := wc_recover_l W Z e im.inj im.full (a := ⟨a,ja_member_ordinal_l Z R oa⟩)
    (R := ⟨R,ja_relation_self_l Z oa rel⟩) code
  have ta : Ja_member_d R A := (show Ja_member_d R T from ut ▸ u.property).transitive_l Z at'
  obtain_dep ⟨v,vx⟩ := hx.enclosed_l Z W e im.inj im.full im.ord (t := ⟨A,ta⟩)
  exact vx ▸ v.property
end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 一个有界的 K 关系足以生成整个遗传片段。 -/
theoremₛ Dj_local_seed_d.predicate_l {t : D.Domain} (card : D.IsCardinal J t)
    (it : M.mem i t.val) (seed : Dj_local_seed_d k ω i t.val T) :
    ∃ a R, M.mem a t.val ∧ M.IsSetRelationOn I R a ∧ Dj_core_d k ω R ∧
      ∀ x, Dj_hered_d k ω t.val x → Ja_member_d R x := by
  have im := dj_core_inner_l Z ω
  let u : D.Domain := ⟨T,seed.2.1.1⟩
  let b : D.Domain := ⟨i,t.property.transitive_l Z it⟩
  obtain_dep ⟨a,ca,f,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) u
  obtain_dep ⟨_,inj⟩ := dj_small_core_l Z hw (a := u) (d := b) seed.2.1
  have below : D.mem a t := by
    have low := ZF.exists_compositionInjection W J bij.1 inj
    rcases KP.ordinal_trichotomy_l l ca.1 card.1 with eq | at' | ta
    · exact (ZF.cardinal_not_le_member_l J W card (μ := b) it (eq ▸ low)).elim
    · exact at'
    · obtainₛ _,inc := ⟪t ↪ a⟫ using J via W, (ca.1.transitive _ ta)
      obtain_dep ⟨_,p⟩ := low
      exact (ZF.cardinal_not_le_member_l J W card (μ := b) it (ZF.exists_compositionInjection W J inc p)).elim
  have tr : D.TransitiveSet u := fun x xt y yx => seed.1 x.val xt y.val yx
  obtain_dep ⟨R,rel,iso⟩ := wc_pullback_l W tr bij
  have out : M.IsSetRelationOn I R.val a.val := by
    constructor
    · intro p pr
      obtain_dep ⟨x,y,pair⟩ := rel.1 ⟨p,R.property.transitive_l Z pr⟩ pr
      exact ⟨x.val,y.val,Model.Forcing.Internal.image_kpair_l (M := D) (N := M) e im.full pair⟩
    · intro x y xy
      obtain_dep ⟨u,v,rfl,rfl,uv⟩ := KP.kp_edge_reflect_l l k e im.inj im.full rel.1 xy
      exact ⟨(rel.2 u v uv).1,(rel.2 u v uv).2⟩
  obtain_dep ⟨A,tc,all⟩ := seed.2.2
  have oa := (KP.kp_ord_image_l l k e im.inj im.full).mp ca.1
  exact ⟨a.val,R.val,below,out,R.property,fun x hx =>
    ja_relation_seed_l Z oa out (wc_image_l W.1 Z.1 e im.inj im.full iso) tc.2.1 (all x hx)⟩

end YesMetaZFC.SetTheory.InnerModel
