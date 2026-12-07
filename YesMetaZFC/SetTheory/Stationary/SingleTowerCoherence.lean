import YesMetaZFC.SetTheory.Stationary.SingleTowerWellFounded
import YesMetaZFC.SetTheory.Stationary.FullPModel
import YesMetaZFC.SetTheory.CumulativeRegularCover

section _merged_0_SingleTowerCollapse
/-! # 单 Woodin 塔的完整秩片段及其实际传递坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
set_option autoImplicit false
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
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
  obtain_dep ⟨r,eq,fn⟩ := ft_image_representative_l Z order generic image hp
  have hA := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1.1
  obtain_dep ⟨w,_,hw',aboveω,reg,lim,_,_⟩ := woodin
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  obtain_dep ⟨μ,μδ,small⟩ := ZFC.inaccessible_member_small_l zC hw aboveω reg lim rank hA
  have μθ := regular.isCardinal.1.transitive δ above μ μδ
  have hAW := ZF.v_mono_l I Z rank rW (regular.isCardinal.1.transitive.memberSubset above) _ hA
  obtain_dep ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z regular μθ small hAW rW fn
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
      obtain_dep ⟨A,a⟩ := ZF.exists_range_of_setFunction Z I r.function r.domain
      obtain_dep ⟨B,b⟩ := ZF.exists_range_of_setFunction Z I t.function t.domain
      obtain_dep ⟨F,ab⟩ := KP.exists_pair (ZF.modelsKP Z) A B
      obtain_dep ⟨D,fd⟩ := KP.exists_pair (ZF.modelsKP Z) F δ
      obtain_dep ⟨θ,W,reg,_,rW,dW⟩ := ZFC.v_regular_cover_l I zC hw D
      have tr := v_transitive_l I rW
      have fW := tr D dW F ((fd F).mpr (.inl rfl))
      have vW := tr D dW δ ((fd δ).mpr (.inr rfl))
      obtain_dep ⟨_,_,_,_,regδ,_,_,_⟩ := woodin
      have δθ := ZF.v_ordinal_height_l Z rW regδ.isCardinal.1 vW
      have fn (k : Ft_rep_m I G) {S : M.Domain} (sF : M.mem S F)
          (read : ∀ x, M.mem x S ↔ ∃ a, Rd_entry_d a x k.graph) :
          M.IsSetFunctionFromTo I k.graph k.condition W :=
        ⟨k.function,k.domain,fun a ha => ((k.domain a).mp ha).imp fun x ax =>
          ⟨tr S (tr F fW S sF) x ((read x).mpr ⟨a,ax⟩),ax⟩⟩
      obtain_dep ⟨jW,iW,hp⟩ := ft_representative_member_l Z order generic r (fn r ((ab A).mpr (.inl rfl)) a)
      obtain_dep ⟨jW',iW',hs⟩ := ft_representative_member_l Z order generic t (fn t ((ab B).mpr (.inr rfl)) b)
      have ne (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
        obtain_dep ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
        exact stat.2.2.1
      exact_pack ⟨θ,W,jW,δθ,reg,rW,iW,hp,((ft_image_eq_l Z order generic ne iW' iW).mpr rfl) ▸ hs⟩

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
  obtain_dep ⟨H,hH,_⟩ := generic.value_set_l Z (ct_order_l Z carrier order) e ground
  obtain_dep ⟨A,q,C,L,quot⟩ := fe_quotient_exists_l Z ZE e ei ef order generic hH W
  have fwd (p : (ft_structure_l Z order generic).Domain) (hp : (ft_structure_l Z order generic).mem p jW) : ∃ B, (extension_l M Z P R P G).mem B C ∧ Fe_corresponds_d Z order generic e W q p B := by
    obtain_dep ⟨r,hr,eq⟩ := ct_rank_rep_l zC hw woodin rank carrier order generic above regular rW image hp
    obtain_dep ⟨B,hB,rB⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨r,hr,rfl⟩)
    exact_pack ⟨B,hB,r,hr,eq,rB⟩
  have back (B : (extension_l M Z P R P G).Domain) (hB : (extension_l M Z P R P G).mem B C) : ∃ p, (ft_structure_l Z order generic).mem p jW ∧ Fe_corresponds_d Z order generic e W q p B := by
    obtain_dep ⟨x,xB⟩ := (quot.range B).mp hB
    obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xB).1
    obtain_dep ⟨jW',ijW',mem⟩ := ft_representative_member_l Z order generic r
      (fn0_function_l (ZF.modelsKP Z) hr.2)
    have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
      obtain_dep ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
      exact stat.2.2.1
    exact_pack ⟨_,((ft_image_eq_l Z order generic ne ijW' image).mpr rfl) ▸ mem,r,hr,rfl,xB⟩
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have ext : Wc_ext_d C L := by
    intro B hB D hD same
    obtain_dep ⟨p,hp,pB⟩ := back B hB
    obtain_dep ⟨r,hr,rD⟩ := back D hD
    apply (pB.equality_l Z order generic quot rD).mp
    apply (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic).1.eq_of_same_members
    intro s
    constructor
    · intro sp
      obtain_dep ⟨F,hF,sF⟩ := fwd s (tr p hp s sp)
      exact (sF.member_l Z order generic quot rD).mpr ((same F hF).mp ((sF.member_l Z order generic quot pB).mp sp))
    · intro sr
      obtain_dep ⟨F,hF,sF⟩ := fwd s (tr r hr s sr)
      exact (sF.member_l Z order generic quot pB).mpr ((same F hF).mpr ((sF.member_l Z order generic quot rD).mp sr))
  obtain_dep ⟨U,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP ZE) (ZF.separates_l ZE) (ct_quotient_wf_l zC hw woodin rank carrier order generic e ei ef ground quot) ext
  refine_pack ⟨A,q,C,L,U,f,quot,iso,(fun p hp => ?_),back⟩
  obtain_dep ⟨B,hB,pB⟩ := fwd p hp
  obtain_dep ⟨x,hx,Bx⟩ := iso.function.2.1 B hB
  exact ⟨x,hx,B,pB,Bx⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_SingleTowerCollapse

section _merged_1_SingleTowerCoherence
/-! # 单塔的不同秩坍塌对同一原始元素取同值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local_alias "N" => ft_structure_l Z order generic

include ZE in
/-- 通过同一张地面代表图，把较小商送到较大秩坍塌。前驱齐全使所得图满足较小商的递归方程。 -/
theorem ct_collapse_coherent_l {W W' : M.Domain} (sub : M.MemberSubset W W')
    {A q C L U f A' q' C' L' U' f' : E.Domain}
    (qu : Fe_quotient_d Z (G := G) e W A q C L) (is : Wc_iso_d C L U f)
    (qu' : Fe_quotient_d Z (G := G) e W' A' q' C' L') (is' : Wc_iso_d C' L' U' f')
    {J : (N).Domain} (tr : (N).TransitiveSet J)
    (back : ∀ a, E.mem a C → ∃ p, (N).mem p J ∧ Fe_corresponds_d Z order generic e W q p a)
    (onto : ∀ p, (N).mem p J → ∃ a, Fe_corresponds_d Z order generic e W q p a)
    {p : (N).Domain} {x y : E.Domain}
    (px : Fe_collapse_d Z order generic e W q f p x)
    (py : Fe_collapse_d Z order generic e W' q' f' p y) : x = y := by
  let η : Env E 3 := ⟨fun i => [q,q',f'].get i,fun _ => q⟩
  let φ : BinarySchema 3 := { code := closedₛ set[5] ⟪∃ t d,
    ⌜rd_entry0_m⌝ₚ(t,⌜(.bound 1 : Term 5)⌝ₛ,⌜(.bound 2 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(t,d,⌜(.bound 3 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(d,⌜(.newest : Term 5)⌝ₛ,⌜(.bound 4 : Term 5)⌝ₛ)⟫ }
  have sat a z : φ.denote η a z ↔ ∃ t d, Rd_entry_d t a q ∧ Rd_entry_d t d q' ∧ Rd_entry_d d z f' := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l ZE.1,Definitional.Term.eval_weaken]
    rfl
  have decode {a z} (h : φ.denote η a z) :
      ∃ p, Fe_corresponds_d Z order generic e W q p a ∧ Fe_collapse_d Z order generic e W' q' f' p z := by
    obtain_dep ⟨t,d,ta,td,dz⟩ := (sat _ _).mp h
    obtain ⟨r,hr,rfl⟩ := (qu.representatives t).mp (qu.function.bound_l ta).1
    have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    exact ⟨_,⟨r,hr,rfl,ta⟩,d,⟨r,hr',rfl,td⟩,dz⟩
  have encode {a z p} (pa : Fe_corresponds_d Z order generic e W q p a)
      (pz : Fe_collapse_d Z order generic e W' q' f' p z) : φ.denote η a z := by
    obtain_dep ⟨r,hr,rfl,ra⟩ := pa
    obtain_dep ⟨d,pd,dz⟩ := pz
    have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    obtain_dep ⟨b,_,rb⟩ := qu'.function.2.1 (e r.graph) ((qu'.representatives _).mpr ⟨r,hr',rfl⟩)
    have br : Fe_corresponds_d Z order generic e W' q' _ b := ⟨r,hr',rfl,rb⟩
    have eq := (br.equality_l Z order generic qu' pd).mp rfl
    exact (sat _ _).mpr ⟨_,d,ra,eq ▸ rb,dz⟩
  obtain_dep ⟨K,kFn,kLaw⟩ := ZF.exists_setFunctionFromTo_of_denote ZE (kp_pair_l (ZF.modelsKP ZE)) φ η
    (source := C) (target := U')
    (fun a ha => by
      obtain_dep ⟨p,_,r,hr,rfl,ra⟩ := back a ha
      have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
      obtain_dep ⟨b,hb,rb⟩ := qu'.function.2.1 (e r.graph) ((qu'.representatives _).mpr ⟨r,hr',rfl⟩)
      obtain_dep ⟨z,_,bz⟩ := is'.function.2.1 b hb
      exact ⟨z,(sat _ _).mpr ⟨_,b,ra,rb,bz⟩⟩)
    (fun a _ x y ax ay => by
      obtain_dep ⟨p,pa,px⟩ := decode ax
      obtain_dep ⟨r,ra,ry⟩ := decode ay
      exact (px.equality_l Z order generic qu' is' ry).mp ((pa.equality_l Z order generic qu ra).mpr rfl))
    (fun a _ _ az => by
      obtain_dep ⟨_,_,pz⟩ := decode az
      exact pz.target_l Z order generic is')
  have k := fn0_of_function_l (ZF.modelsKP ZE) kFn
  have eqn (a z : E.Domain) (az : Rd_entry_d a z K) (w : E.Domain) :
      E.mem w z ↔ ∃ b, E.mem b C ∧ Rd_entry_d b a L ∧ Rd_entry_d b w K := by
    obtain_dep ⟨p,hp,pa⟩ := back a (k.bound_l az).1
    obtain_dep ⟨s,sa,sz⟩ := decode ((kLaw a z).mp az).2
    have pz : Fe_collapse_d Z order generic e W' q' f' p z :=
      ((sa.equality_l Z order generic qu pa).mpr rfl) ▸ sz
    constructor
    · intro wz
      have hwU := is'.transitive z (k.bound_l az).2 w wz
      obtain_dep ⟨d,_,dw⟩ := is'.onto w hwU
      obtain_dep ⟨t,td⟩ := (qu'.range d).mp (is'.function.bound_l dw).1
      obtain ⟨r,hr,rfl⟩ := (qu'.representatives t).mp (qu'.function.bound_l td).1
      have rw : Fe_collapse_d Z order generic e W' q' f' (ft_class_l Z order generic r) w :=
        ⟨d,⟨r,hr,rfl,td⟩,dw⟩
      have rp := (rw.member_l Z order generic qu' is' pz).mpr wz
      obtain_dep ⟨b,rb⟩ := onto _ (tr p hp _ rp)
      exact ⟨b,rb.target_l Z order generic qu,(rb.member_l Z order generic qu pa).mp rp,
        (kLaw b w).mpr ⟨rb.target_l Z order generic qu,encode rb rw⟩⟩
    · rintro ⟨b,hb,ba,bw⟩
      obtain_dep ⟨r,rb,rw⟩ := decode ((kLaw b w).mp bw).2
      exact (rw.member_l Z order generic qu' is' pz).mp ((rb.member_l Z order generic qu pa).mpr ba)
  have graph : Wc_graph_d C L K :=
    ⟨kFn.1.1,fun a x ax => ⟨(k.bound_l ax).1,
      fun b hb _ => (k.2.1 b hb).imp fun _ hy => hy.2,eqn a x ax⟩⟩
  obtain_dep ⟨a,pa,ax⟩ := px
  have ay := (kLaw a y).mpr ⟨pa.target_l Z order generic qu,encode pa py⟩
  exact wc_value_unique_l ZE.1 (ZF.separates_l ZE) (is.well_founded_l (ZF.modelsKP ZE)) ⟨f,is.graph_l,ax⟩ ⟨K,graph,ay⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_SingleTowerCoherence
