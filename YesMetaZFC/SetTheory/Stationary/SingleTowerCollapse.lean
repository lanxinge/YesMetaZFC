import YesMetaZFC.SetTheory.Stationary.SingleTowerWellFounded
import YesMetaZFC.SetTheory.Stationary.FullPModel
import YesMetaZFC.SetTheory.CumulativeRegularCover

/-! # 单 Woodin 塔的完整秩片段及其实际传递坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
set_option autoImplicit false
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)

include hw woodin rank carrier in
/-- 每个正规的较高秩层都容纳有界取值代表的全部图。 -/
theorem ct_rank_rep_l {θ W : M.Domain} (above : M.mem δ θ) (regular : M.IsRegularCardinal I θ)
    (rW : V_d I θ W) {p jW : (ft_structure_l Z order generic).Domain}
    (image : Ft_image_d Z order generic W jW) (hp : (ft_structure_l Z order generic).mem p jW) :
    ∃ r : Ft_rep_m I G, Fe_bounded_d Z W r ∧ ft_class_l Z order generic r = p := by
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order generic image hp
  have hA := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1.1
  obtain ⟨w,_,hw',aboveω,reg,lim,_,_⟩ := woodin
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  obtain ⟨μ,μδ,small⟩ := ZFC.inaccessible_member_small_l zC hw aboveω reg lim rank hA
  have μθ := regular.isCardinal.1.transitive δ above μ μδ
  have hAW := ZF.v_mono_l I Z rank rW (regular.isCardinal.1.transitive.memberSubset above) _ hA
  obtain ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z regular μθ small hAW rW fn
  exact ⟨r,⟨graph,fn0_of_function_l (ZF.modelsKP Z) fn⟩,eq⟩

include hw rank carrier in
/-- 取常值像保持传递性，因而秩片段包含其元素的全部原始前驱。 -/
theorem ct_image_transitive_l {W : M.Domain} (tr : M.TransitiveSet W)
    {jW : (ft_structure_l Z order generic).Domain} (image : Ft_image_d Z order generic W jW) :
    (ft_structure_l Z order generic).TransitiveSet jW := by
  let φ : Formula 1 1 := Formula.forallMem .newest
    (Formula.forallMem .newest (.mem .newest (.bound 2)))
  let ρ : Env M 1 := ⟨fun _ => W,fun _ => W⟩
  let σ : Env (ft_structure_l Z order generic) 1 := ⟨fun _ => jW,fun _ => jW⟩
  have src : Formula.satisfies ρ φ := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff]
    exact tr
  have dst := (ft_project_elementary_l zC hw rank (Ct_carrier_d.refines_l I carrier)
    order generic φ (by decide) ρ σ (fun _ => image)).mpr src
  simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff] at dst
  exact dst

include hw woodin carrier in
/-- 任意有限组原始元素共属于一个实际的正规秩层的常值像。 -/
theorem ct_rank_pair_cover_l (p s : (ft_structure_l Z order generic).Domain) :
    ∃ θ W jW, M.mem δ θ ∧ M.IsRegularCardinal I θ ∧ V_d I θ W ∧ Ft_image_d Z order generic W jW ∧
      (ft_structure_l Z order generic).mem p jW ∧ (ft_structure_l Z order generic).mem s jW := by
  induction p using Quotient.inductionOn with
  | h r =>
    induction s using Quotient.inductionOn with
    | h t =>
      obtain ⟨A,a⟩ := ZF.exists_range_of_setFunction Z I r.function r.domain
      obtain ⟨B,b⟩ := ZF.exists_range_of_setFunction Z I t.function t.domain
      obtain ⟨F,ab⟩ := KP.exists_pair (ZF.modelsKP Z) A B
      obtain ⟨D,fd⟩ := KP.exists_pair (ZF.modelsKP Z) F δ
      obtain ⟨θ,W,reg,_,rW,dW⟩ := ZFC.v_regular_cover_l I zC hw D
      have tr := v_transitive_l I rW
      have fW := tr D dW F ((fd F).mpr (.inl rfl))
      have vW := tr D dW δ ((fd δ).mpr (.inr rfl))
      obtain ⟨_,_,_,_,regδ,_,_,_⟩ := woodin
      have δθ := ZF.v_ordinal_height_l Z rW regδ.isCardinal.1 vW
      have fn (k : Ft_rep_m I G) {S : M.Domain} (sF : M.mem S F)
          (read : ∀ x, M.mem x S ↔ ∃ a, Rd_entry_d a x k.graph) :
          M.IsSetFunctionFromTo I k.graph k.condition W :=
        ⟨k.function,k.domain,fun a ha => ((k.domain a).mp ha).imp fun x ax =>
          ⟨tr S (tr F fW S sF) x ((read x).mpr ⟨a,ax⟩),ax⟩⟩
      obtain ⟨jW,iW,hp⟩ := ft_representative_member_l Z order generic r (fn r ((ab A).mpr (.inl rfl)) a)
      obtain ⟨jW',iW',hs⟩ := ft_representative_member_l Z order generic t (fn t ((ab B).mpr (.inr rfl)) b)
      have ne (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
        obtain ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
        exact stat.2.2.1
      exact ⟨θ,W,jW,δθ,reg,rW,iW,hp,((ft_image_eq_l Z order generic ne iW' iW).mpr rfl) ▸ hs⟩

variable (e : M.Domain → (extension_l M (ZFC.models_zf_l zC) P R P G).Domain) (ei : Function.Injective e)
  (ef : ∀ a y, (extension_l M (ZFC.models_zf_l zC) P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  (ground : ∀ a, Gval_d M P R P G a (e a))

include hw woodin rank carrier ei ef ground in
/-- 坍塌的源是完整的原始秩片段，映射使用扩张内实际商图与实际递归图。 -/
theorem ct_rank_collapse_l {θ W : M.Domain} (above : M.mem δ θ) (regular : M.IsRegularCardinal I θ)
    (rW : V_d I θ W) {jW : (ft_structure_l Z order generic).Domain} (image : Ft_image_d Z order generic W jW) :
    ∃ A q C L U f, Fe_quotient_d Z (G := G) e W A q C L ∧ Wc_iso_d C L U f ∧
      (∀ p, (ft_structure_l Z order generic).mem p jW →
        ∃ x, (extension_l M Z P R P G).mem x U ∧ Fe_collapse_d Z order generic e W q f p x) ∧
      (∀ B, (extension_l M Z P R P G).mem B C →
        ∃ p, (ft_structure_l Z order generic).mem p jW ∧ Fe_corresponds_d Z order generic e W q p B) := by
  let ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
  obtain ⟨H,hH,_⟩ := generic.value_set_l Z (ct_order_l Z carrier order) e ground
  obtain ⟨A,q,C,L,quot⟩ := fe_quotient_exists_l Z ZE e ei ef order generic hH W
  have fwd (p : (ft_structure_l Z order generic).Domain) (hp : (ft_structure_l Z order generic).mem p jW) : ∃ B, (extension_l M Z P R P G).mem B C ∧ Fe_corresponds_d Z order generic e W q p B := by
    obtain ⟨r,hr,eq⟩ := ct_rank_rep_l zC hw woodin rank carrier order generic above regular rW image hp
    obtain ⟨B,hB,rB⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨r,hr,rfl⟩)
    exact ⟨B,hB,r,hr,eq,rB⟩
  have back (B : (extension_l M Z P R P G).Domain) (hB : (extension_l M Z P R P G).mem B C) : ∃ p, (ft_structure_l Z order generic).mem p jW ∧ Fe_corresponds_d Z order generic e W q p B := by
    obtain ⟨x,xB⟩ := (quot.range B).mp hB
    obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xB).1
    obtain ⟨jW',ijW',mem⟩ := ft_representative_member_l Z order generic r
      (fn0_function_l (ZF.modelsKP Z) hr.2)
    have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
      obtain ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
      exact stat.2.2.1
    exact ⟨_,((ft_image_eq_l Z order generic ne ijW' image).mpr rfl) ▸ mem,r,hr,rfl,xB⟩
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have ext : Wc_ext_d C L := by
    intro B hB D hD same
    obtain ⟨p,hp,pB⟩ := back B hB
    obtain ⟨r,hr,rD⟩ := back D hD
    apply (pB.equality_l Z order generic quot rD).mp
    apply (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic).1.eq_of_same_members
    intro s
    constructor
    · intro sp
      obtain ⟨F,hF,sF⟩ := fwd s (tr p hp s sp)
      exact (sF.member_l Z order generic quot rD).mpr ((same F hF).mp ((sF.member_l Z order generic quot pB).mp sp))
    · intro sr
      obtain ⟨F,hF,sF⟩ := fwd s (tr r hr s sr)
      exact (sF.member_l Z order generic quot pB).mpr ((same F hF).mpr ((sF.member_l Z order generic quot rD).mp sr))
  obtain ⟨U,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP ZE) (ZF.separates_l ZE) (ct_quotient_wf_l zC hw woodin rank carrier order generic e ei ef ground quot) ext
  refine ⟨A,q,C,L,U,f,quot,iso,(fun p hp => ?_),back⟩
  obtain ⟨B,hB,pB⟩ := fwd p hp
  obtain ⟨x,hx,Bx⟩ := iso.function.2.1 B hB
  exact ⟨x,hx,B,pB,Bx⟩

end YesMetaZFC.SetTheory.Stationary
