import YesMetaZFC.SetTheory.Stationary.SingleTowerCoherence

/-! # 独立可数塔的整体传递坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local notation "N" => ft_structure_l (ZFC.models_zf_l zC) order generic

def Ct_copy_d (p : (N).Domain) (x : E.Domain) : Prop :=
  ∃ θ W jW A q C L U f, V_d I θ W ∧ Ft_image_d Z order generic W jW ∧
    (N).TransitiveSet jW ∧ Fe_quotient_d Z (G := G) e W A q C L ∧ Wc_iso_d C L U f ∧
    (∀ r, (N).mem r jW → ∃ y, Fe_collapse_d Z order generic e W q f r y) ∧
    (∀ a, E.mem a C → ∃ r, (N).mem r jW ∧ Fe_corresponds_d Z order generic e W q r a) ∧
    Fe_collapse_d Z order generic e W q f p x

theorem Ct_copy_d.unique_l (ZE : E.Models ZF) {p : (N).Domain} {x y : E.Domain}
    (px : Ct_copy_d zC order generic e p x) (py : Ct_copy_d zC order generic e p y) : x = y := by
  obtain ⟨θ,W,jW,A,q,C,L,U,f,rW,iW,tr,qu,is,fwd,back,px⟩ := px
  obtain ⟨η,S,jS,A',q',C',L',U',f',rS,iS,ts,qu',is',fwd',back',py⟩ := py
  have cmp (α β : M.Domain) (ha : M.IsOrdinal α) (hb : M.IsOrdinal β) :
      M.MemberSubset α β ∨ M.MemberSubset β α := by
    let k := ZF.modelsKP Z
    rcases ha.trichotomy Z.1 hb (KP.difference_exists_d k) (KP.intersection_exists_d k α β) with hh | hh | hh
    · exact .inl (fun a h => (hh a).mp h)
    · exact .inl (hb.transitive.memberSubset hh)
    · exact .inr (ha.transitive.memberSubset hh)
  have dom {α β V W jW A q C L U f}
      (sub : M.MemberSubset α β) (rV : V_d I α V) (rW : V_d I β W)
      (tr : (N).TransitiveSet jW) (qu : Fe_quotient_d Z (G := G) e V A q C L) (is : Wc_iso_d C L U f)
      (fwd : ∀ p, (N).mem p jW → ∃ y, Fe_collapse_d Z order generic e V q f p y)
      (back : ∀ a, E.mem a C → ∃ p, (N).mem p jW ∧ Fe_corresponds_d Z order generic e V q p a)
      {A' q' C' L' U' f'} (qu' : Fe_quotient_d Z (G := G) e W A' q' C' L') (is' : Wc_iso_d C' L' U' f')
      {x y} (px : Fe_collapse_d Z order generic e V q f p x)
      (py : Fe_collapse_d Z order generic e W q' f' p y) : x = y :=
    ct_collapse_coherent_l Z ZE order generic e (ZF.v_mono_l I Z rV rW sub) qu is qu' is' tr back
      (fun r hr => by
        obtain ⟨y,b,rb,_⟩ := fwd r hr
        exact ⟨b,rb⟩) px py
  rcases cmp θ η (v_ordinal_l I rW) (v_ordinal_l I rS) with sub | sub
  · exact dom sub rW rS tr qu is fwd back qu' is' px py
  · exact (dom sub rS rW ts qu' is' fwd' back' qu is py px).symm

variable {ω δ V : M.Domain}
  (hw : M.IsOmega ω)
  (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω V P)
variable (i : M.Domain → (extension_l M (ZFC.models_zf_l zC) P R P G).Domain)
  (ii : Function.Injective i)
  (ifull : ∀ a x, (extension_l M (ZFC.models_zf_l zC) P R P G).mem x (i a) ↔ ∃ b, M.mem b a ∧ i b = x)
  (ig : ∀ a, Gval_d M P R P G a (i a))
local notation "FExt" => extension_l M (ZFC.models_zf_l zC) P R P G

include hw woodin rank carrier ii ifull ig in
/-- 未截断的原始塔商有传递坍塌。每个值及其全部前驱都来自原扩张内的实际集合坍塌。 -/
theorem ct_collapse_l :
    (∀ p, ∃ x, Ct_copy_d zC order generic i p x) ∧
    (∀ p x, Ct_copy_d zC order generic i p x → ∀ y, (FExt).mem y x ↔
      ∃ s, (N).mem s p ∧ Ct_copy_d zC order generic i s y) ∧
    (∀ p s x y, Ct_copy_d zC order generic i p x → Ct_copy_d zC order generic i s y →
      (p = s ↔ x = y) ∧ ((N).mem p s ↔ (FExt).mem x y)) := by
  let ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
  have together (p s : (N).Domain) :
      ∃ x y, Ct_copy_d zC order generic i p x ∧ Ct_copy_d zC order generic i s y ∧
        (p = s ↔ x = y) ∧ ((N).mem p s ↔ (FExt).mem x y) := by
    obtain ⟨θ,W,jW,above,reg,rW,image,hp,hs⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic p s
    obtain ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier
      order generic i ii ifull ig above reg rW image
    have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
    have full r hr := (fw r hr).imp fun _ hy => hy.2
    obtain ⟨x,_,px⟩ := fw p hp
    obtain ⟨y,_,sy⟩ := fw s hs
    exact ⟨x,y,⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,full,bk,px⟩,
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,full,bk,sy⟩,
      px.equality_l Z order generic qu is sy,px.member_l Z order generic qu is sy⟩
  have compare p s x y (px : Ct_copy_d zC order generic i p x) (sy : Ct_copy_d zC order generic i s y) :
      (p = s ↔ x = y) ∧ ((N).mem p s ↔ (FExt).mem x y) := by
    obtain ⟨v,w,pv,sw,h⟩ := together p s
    have ex := px.unique_l zC order generic i ZE pv
    have ey := sy.unique_l zC order generic i ZE sw
    exact ex ▸ ey ▸ h
  refine ⟨fun p => (together p p).imp fun _ h => h.elim fun _ h => h.1,?_,compare⟩
  intro p x px y
  refine ⟨?_,fun ⟨s,sp,sy⟩ => (compare s p y x sy px).2.mp sp⟩
  intro yx
  obtain ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fw,bk,a,pa,ax⟩ := px
  obtain ⟨b,hb,by'⟩ := is.onto y (is.transitive x (is.function.bound_l ax).2 y yx)
  obtain ⟨s,_,sb⟩ := bk b hb
  have sp := (sb.member_l Z order generic qu pa).mpr
    ((is.member b hb a (is.function.bound_l ax).1 y (is.function.bound_l by').2 x
      (is.function.bound_l ax).2 by' ax).mpr yx)
  exact ⟨s,sp,θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fw,bk,b,sb,by'⟩

end YesMetaZFC.SetTheory.Stationary
