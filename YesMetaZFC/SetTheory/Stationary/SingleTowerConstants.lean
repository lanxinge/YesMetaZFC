import YesMetaZFC.SetTheory.Stationary.SingleTowerCoherence

section _merged_0_SingleTowerUniverse
/-! # 独立可数塔的整体传递坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic

noncomputable def Ct_copy_d (p : (N).Domain) (x : E.Domain) : Prop :=
  ∃ θ W jW A q C L U f, V_d I θ W ∧ Ft_image_d Z order generic W jW ∧
    (N).TransitiveSet jW ∧ Fe_quotient_d Z (G := G) e W A q C L ∧ Wc_iso_d C L U f ∧
    (∀ r, (N).mem r jW → ∃ y, Fe_collapse_d Z order generic e W q f r y) ∧
    (∀ a, E.mem a C → ∃ r, (N).mem r jW ∧ Fe_corresponds_d Z order generic e W q r a) ∧
    Fe_collapse_d Z order generic e W q f p x

theorem Ct_copy_d.unique_l (ZE : E.Models ZF) {p : (N).Domain} {x y : E.Domain}
    (px : Ct_copy_d zC order generic e p x) (py : Ct_copy_d zC order generic e p y) : x = y := by
  obtain_dep ⟨θ,W,jW,A,q,C,L,U,f,rW,iW,tr,qu,is,fwd,back,px⟩ := px
  obtain_dep ⟨η,S,jS,A',q',C',L',U',f',rS,iS,ts,qu',is',fwd',back',py⟩ := py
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
        obtain_dep ⟨y,b,rb,_⟩ := fwd r hr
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
local_alias "FExt" => extension_l M (ZFC.models_zf_l zC) P R P G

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
    obtain_dep ⟨θ,W,jW,above,reg,rW,image,hp,hs⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic p s
    obtain_dep ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier
      order generic i ii ifull ig above reg rW image
    have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
    have full r hr := (fw r hr).imp fun _ hy => hy.2
    obtain_dep ⟨x,_,px⟩ := fw p hp
    obtain_dep ⟨y,_,sy⟩ := fw s hs
    exact_pack ⟨x,y,⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,full,bk,px⟩,
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,full,bk,sy⟩,
      px.equality_l Z order generic qu is sy,px.member_l Z order generic qu is sy⟩
  have compare p s x y (px : Ct_copy_d zC order generic i p x) (sy : Ct_copy_d zC order generic i s y) :
      (p = s ↔ x = y) ∧ ((N).mem p s ↔ (FExt).mem x y) := by
    obtain_dep ⟨v,w,pv,sw,h⟩ := together p s
    have ex := px.unique_l zC order generic i ZE pv
    have ey := sy.unique_l zC order generic i ZE sw
    exact ex ▸ ey ▸ h
  refine ⟨fun p => (together p p).imp fun _ h => h.elim fun _ h => h.1,?_,compare⟩
  intro p x px y
  refine ⟨?_,fun ⟨s,sp,sy⟩ => (compare s p y x sy px).2.mp sp⟩
  intro yx
  obtain_dep ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fw,bk,a,pa,ax⟩ := px
  obtain_dep ⟨b,hb,by'⟩ := is.onto y (is.transitive x (is.function.bound_l ax).2 y yx)
  obtain_dep ⟨s,_,sb⟩ := bk b hb
  have sp := (sb.member_l Z order generic qu pa).mpr
    ((is.member b hb a (is.function.bound_l ax).1 y (is.function.bound_l by').2 x
      (is.function.bound_l ax).2 by' ax).mpr yx)
  exact_pack ⟨s,sp,θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fw,bk,b,sb,by'⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_SingleTowerUniverse

section _merged_1_SingleTowerConstants
/-! # 单塔坍塌中的真正常值像表 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic

/-- 用固定的实际泛型条件为整个地面集合编译常值图，再与真实商图和坍塌复合。 -/
theorem ct_constant_table_l (ZE : E.Models ZF) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {θ W T D X : M.Domain} (lim : M.IsLimitOrdinal θ) (rW : V_d I θ W)
    (tW : M.mem T W) (dW : M.mem D W) (gD : G D) (un : M.IsUnionOf X D)
    {A q C L U f : E.Domain} (qu : Fe_quotient_d Z (G := G) e W A q C L) (is : Wc_iso_d C L U f) :
    ∃ H, Fn0_d (e T) U H ∧ ∀ x y, Rd_entry_d (e x) y H → ∃ p,
      Ft_image_d Z order generic x p ∧ Fe_collapse_d Z order generic e W q f p y := by
  let η : Env M 2 := ⟨Fin.cases D (fun _ => W),fun _ => W⟩
  let ψ : Formula 1 4 := .conj (fn0_m (.bound 2) (.bound 3) .newest)
    (Formula.forallMem (.bound 2) (rd_entry0_m .newest (.bound 2) (.bound 1)))
  let φ : BinarySchema 2 := { code := closedₛ[by decide] ψ }
  have law x g : φ.denote η x g ↔ Fn0_d D W g ∧
      ∀ p, M.mem p D → Rd_entry_d p x g := by
    simp only [φ,ψ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨B,bW,dB,tB⟩ := v_joint_bound_l I rW dW tW
  obtain_dep ⟨K,kFn,kLaw⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ η (source := T) (target := W)
    (fun x hx => by
      obtain_dep ⟨g,gf,read⟩ := ZF.exists_constantFunction Z I (source := D) (v_transitive_l I rW T tW x hx)
      exact ⟨g,(law x g).mpr ⟨fn0_of_function_l (ZF.modelsKP Z) gf,fun p hp => (read p x).mpr ⟨hp,rfl⟩⟩⟩)
    (fun x _ g g' hg hg' =>
      ((law x g).mp hg).1.ext_l Z.1 ((law x g').mp hg').1
        (fun p hp => ⟨x,((law x g).mp hg).2 p hp,((law x g').mp hg').2 p hp⟩))
    (fun x g hx hg => by
      obtain_dep ⟨fn,read⟩ := (law x g).mp hg
      refine v_relation_mem_l I rW lim bW (fun p hp => ?_)
      obtain_dep ⟨a,ha,b,hb,code⟩ := fn.1 p hp
      have ab : Rd_entry_d a b g := ⟨p,code,hp⟩
      have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 a b x ab (read a ha)
      exact ⟨a,dB a ha,b,eq.symm ▸ tB x hx,code⟩)
  have rep x g (xg : M.PairMember I x g K) :
      ∃ r : Ft_rep_m I G, r.graph = g ∧ Fe_bounded_d Z W r ∧ Ft_const_d I x r := by
    obtain_dep ⟨fn,read⟩ := (law x g).mp ((kLaw x g).mp xg).2
    have gf := fn0_function_l (ZF.modelsKP Z) fn
    let r : Ft_rep_m I G := ⟨D,X,un,g,gf.1,gf.2.1,gD⟩
    exact ⟨r,rfl,⟨kFn.output_mem_of_pairMember xg,fn⟩,read⟩
  have kE := (fe_fn_image_l Z.1 ZE.1 e ei ef T W K).mp (fn0_of_function_l (ZF.modelsKP Z) kFn)
  have kA : Fn0_d (e T) A (e K) := kE.retarget_l (fun {a b} ab => by
    obtain_dep ⟨x,g,xg,rfl,rfl⟩ := (image_entries_l e ef kFn.1.1 a b).mp ab
    obtain_dep ⟨r,rg,rb,_⟩ := rep x g xg
    exact (qu.representatives _).mpr ⟨r,rb,congrArg e rg⟩)
  obtain_dep ⟨J,j⟩ := cp0_exists_l (ZF.modelsKP ZE) kA qu.function
  obtain_dep ⟨H,h⟩ := cp0_exists_l (ZF.modelsKP ZE) j.1 is.function
  refine ⟨H,h.1,fun x y xy => ?_⟩
  have hx := (image_member_l e ei ef).mp (h.1.bound_l xy).1
  obtain_dep ⟨g,_,xg⟩ := kFn.2.2 x hx
  obtain_dep ⟨r,rfl,rb,ir⟩ := rep x g xg
  have xgE := (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 x r.graph K).mp xg
  obtain_dep ⟨b,_,gb⟩ := qu.function.2.1 (e r.graph) ((qu.representatives _).mpr ⟨r,rb,rfl⟩)
  exact ⟨_,⟨r,ir,rfl⟩,b,⟨r,rb,rfl,gb⟩,(h.value_l j.1 is.function ((j.value_l kA qu.function xgE).mpr gb)).mp xy⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_SingleTowerConstants
