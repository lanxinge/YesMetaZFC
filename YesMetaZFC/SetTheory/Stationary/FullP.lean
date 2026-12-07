import YesMetaZFC.SetTheory.Stationary.FullGroundTable
import YesMetaZFC.SetTheory.Stationary.FullGroundCover
import YesMetaZFC.SetTheory.Stationary.FullPCorrespondence
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion
import YesMetaZFC.SetTheory.Stationary.FullPHeight

section _merged_0_FullExtensionGround
/-! # 实际扩张中 P 对地面低秩集合的覆盖

地面常值表、商图、最终坍塌图以及种子坍塌图的实际像依次复合，得到
check(T) 上的真实成员递归图。扩张内部递归唯一性将其识别为恒等图，
因此全部 check(x) 都属于 P；不对地模型作外部良基归纳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
variable (above : M.mem ω m) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L U f : E.Domain} (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  (iso : Wc_iso_d C L U f)
include hω rank carrier order generic above regular strong hE inj full quot iso

omit above regular strong in
private theorem fe_ground_collapse_map_l {T : M.Domain} (limit : M.IsLimitOrdinal m)
    (hT : M.mem T V) (transT : M.TransitiveSet T) : ∃ J, Fn0_d (e T) U J ∧
      ∀ a, M.mem a T → ∀ x, Rd_entry_d (e a) x J ↔
        ∃ p, Ft_image_d Z order generic a p ∧ Fe_collapse_d Z order generic e V q f p x := by
  obtain_dep ⟨H,fn,read⟩ := fe_ground_image_map_l hZFC hω limit rank carrier order generic hE e inj full quot hT transT
  obtain_dep ⟨J,comp⟩ := cp0_exists_l (ZF.modelsKP hE) fn iso.function
  refine ⟨J,comp.1,fun a ha x => ?_⟩
  obtain_dep ⟨D,hD,aD⟩ := fn.2.1 (e a) ((image_member_l e inj full).mpr ha)
  obtain_dep ⟨p,ap,pD⟩ := read a ha D aD
  constructor
  · exact fun ax => ⟨p,ap,D,pD,(comp.value_l fn iso.function aD).mp ax⟩
  · rintro ⟨r,ar,rx⟩
    obtain_dep ⟨y,_,Dy⟩ := iso.function.2.1 D hD
    have pr := (ft_image_eq_l Z order generic (fun _ => ft_generic_point_l Z carrier generic) ap ar).mpr rfl
    have yx := (Fe_collapse_d.equality_l Z order generic quot iso ⟨D,pD,Dy⟩ rx).mp pr
    exact (comp.value_l fn iso.function aD).mpr (yx ▸ Dy)

omit hω rank above regular strong inj in
private theorem fe_collapse_identity_l {X K : E.Domain} {S : M.Domain} (transS : M.TransitiveSet S)
    {W : (N).Domain} (hW : Ft_image_d Z order generic V W) (fn : Fn0_d (e S) X K)
    {F : M.Domain → (N).Domain → Prop}
    (read : ∀ a, M.mem a S → ∀ x, Rd_entry_d (e a) x K ↔
      ∃ p, F a p ∧ Fe_collapse_d Z order generic e V q f p x)
    (pred : ∀ a, M.mem a S → ∀ p, F a p → ∀ r, (N).mem r p ↔ ∃ b, M.mem b a ∧ F b r) :
    ∀ a p x, M.mem a S → F a p → Fe_collapse_d Z order generic e V q f p x → x = e a := by
  have equation a x (ax : Rd_entry_d a x K) y : E.mem y x ↔ ∃ b, E.mem b a ∧ Rd_entry_d b y K := by
    obtain ⟨z,hz,rfl⟩ := (full S a).mp (fn.bound_l ax).1
    obtain_dep ⟨p,zp,px⟩ := (read z hz x).mp ax
    constructor
    · intro yx
      obtain_dep ⟨r,rp,ry⟩ := (px.predecessors_l Z order generic quot iso carrier hW y).mp yx
      obtain_dep ⟨w,wz,wr⟩ := (pred z hz p zp r).mp rp
      exact ⟨e w,(full z _).mpr ⟨w,wz,rfl⟩,(read w (transS z hz w wz) y).mpr ⟨r,wr,ry⟩⟩
    · rintro ⟨b,bz,by'⟩
      obtain ⟨w,wz,rfl⟩ := (full z b).mp bz
      obtain_dep ⟨r,wr,ry⟩ := (read w (transS z hz w wz) y).mp by'
      exact (ry.member_l Z order generic quot iso px).mp ((pred z hz p zp r).mpr ⟨w,wz,wr⟩)
  have transE : E.TransitiveSet (e S) := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (full S a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full x b).mp hb
    exact (full S (e y)).mpr ⟨y,transS x hx y hy,rfl⟩
  intro a p x ha ap px
  exact fe_recursion_identity_l hE transE fn equation (e a) x ((read a ha x).mpr ⟨p,ap,px⟩)

omit above regular strong in
/-- 常值像若逐层穷尽传递小集的成员，实际坍塌就固定这些地面对象。 -/
theorem fe_ground_fixed_l {T : M.Domain} (limit : M.IsLimitOrdinal m) (hT : M.mem T V)
    (transT : M.TransitiveSet T) {W : (N).Domain} (hW : Ft_image_d Z order generic V W)
    (pred : ∀ a, M.mem a T → ∀ p, Ft_image_d Z order generic a p → ∀ r,
      (N).mem r p ↔ ∃ b, M.mem b a ∧ Ft_image_d Z order generic b r) :
    ∀ a p x, M.mem a T → Ft_image_d Z order generic a p →
      Fe_collapse_d Z order generic e V q f p x → x = e a := by
  obtain_dep ⟨J,fn,read⟩ := fe_ground_collapse_map_l hZFC hω rank carrier order generic hE e inj full quot iso limit hT transT
  exact fe_collapse_identity_l hZFC carrier order generic hE e full quot iso transT hW fn read pred

/-- 传递地面小集上的实际复合图满足完整成员递归，因而逐点恒等。 -/
theorem fe_ground_copy_identity_l {T : M.Domain} (hT : M.mem T V)
    (transT : M.TransitiveSet T) {W : (N).Domain} (hW : Ft_image_d Z order generic V W)
    {s : Ft_rep_m I G} {B F : (N).Domain} (seed : Ft_seed_d I T s)
    (hsW : (N).mem (ft_class_l Z order generic s) W) (hBW : (N).mem B W) (hFW : (N).mem F W)
    (transB : (N).TransitiveSet B) (mc : Mc_iso_d (ft_class_l Z order generic s) B F) :
    ∀ a p x, M.mem a T → Ft_copy_d hZFC order generic F a p →
      Fe_collapse_d Z order generic e V q f p x → x = e a := by
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨k,hk⟩ := ft_image_total_l Z order generic m
  have transW := (ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hW).2.1
  have pred := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB mc).2.2
  obtain_dep ⟨S',_,sS⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso hW hsW
  obtain_dep ⟨B',hB',bB⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso hW hBW
  obtain_dep ⟨F',_,fF⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso hW hFW
  have fnF := (Fe_collapse_d.function_l hZFC hω above regular strong rank carrier order generic
    quot iso hW transW hE.1 sS bB fF).mp mc.function
  obtain_dep ⟨J,fn,readJ⟩ := fe_ground_collapse_map_l hZFC hω rank carrier order generic hE e inj full quot iso limit hT transT
  have fnJ : Fn0_d (e T) S' J := fn.retarget_l (fun {a} {y} ay => by
    obtain ⟨x,hx,rfl⟩ := (full T a).mp (fn.bound_l ay).1
    obtain_dep ⟨p,image,py⟩ := (readJ x hx y).mp ay
    exact (py.member_l Z order generic quot iso sS).mp
      ((ft_seed_exact_l hZFC hω rank carrier order generic seed p).mpr ⟨x,hx,image⟩))
  obtain_dep ⟨K,compK⟩ := cp0_exists_l (ZF.modelsKP hE) fnJ fnF
  have readK x (hx : M.mem x T) y : Rd_entry_d (e x) y K ↔
      ∃ p, Ft_copy_d hZFC order generic F x p ∧ Fe_collapse_d Z order generic e V q f p y := by
    obtain_dep ⟨a,_,xa⟩ := fnJ.2.1 (e x) ((image_member_l e inj full).mpr hx)
    obtain_dep ⟨r,image,ra⟩ := (readJ x hx a).mp xa
    constructor
    · intro xy
      obtain_dep ⟨p,_,py⟩ := fe_collapse_backward_l Z order generic quot iso carrier hW
        (iso.transitive B' hB' y (compK.1.bound_l xy).2)
      have rp := (Fe_collapse_d.entry_l hZFC hω above regular strong rank carrier order generic
        quot iso hW transW hE.1 ra py fF).mpr ((compK.value_l fnJ fnF xa).mp xy)
      exact ⟨p,⟨r,image,rp⟩,py⟩
    · rintro ⟨p,⟨r',image',rp⟩,py⟩
      have eq := (ft_image_eq_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) image' image).mpr rfl
      exact (compK.value_l fnJ fnF xa).mpr
        ((Fe_collapse_d.entry_l hZFC hω above regular strong rank carrier order generic
          quot iso hW transW hE.1 ra py fF).mp (eq ▸ rp))
  exact fe_collapse_identity_l hZFC carrier order generic hE e full quot iso transT hW compK.1 readK (fun a _ => pred a)

/-- 真实种子坍塌图的全部像在最终坍塌中逐点成为地面对象。 -/
theorem fe_ground_transitive_cover_l {T : M.Domain} (hT : M.mem T V)
    (transT : M.TransitiveSet T) : E.MemberSubset (e T) U := by
  obtain_dep ⟨k,W,hk,hW,_,transW,_,_⟩ := ft_rank_model_exists_l hZFC hω rank carrier order generic above regular strong
  obtain_dep ⟨s,B,F,seed,hsW,hBW,hFW,transB,mc⟩ :=
    ft_ground_transitive_collapse_l hZFC hω rank carrier order generic above regular strong hk hW hT transT
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (full T x).mp hx
  obtain_dep ⟨p,hp,copy⟩ := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB mc).1 a ha
  obtain_dep ⟨y,hy,value⟩ := fe_collapse_forward_l hZFC hω above regular strong
    rank carrier order generic quot iso hW (transW B hBW p hp)
  exact fe_ground_copy_identity_l hZFC hω rank carrier order generic above regular strong hE e inj full quot iso
    hT transT hW seed hsW hBW hFW transB mc a p y ha copy value ▸ hy

/-- 每个地面 V_m 元素的真实 check 像属于同一个已经构造的 P。 -/
theorem fe_ground_cover_l {x : M.Domain} (hx : M.mem x V) : E.mem (e x) U := by
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨α,B,hα,rankB,sub⟩ := (ZF.v_unfold_l I Z rank x).mp hx
  obtain_dep ⟨β,hβ,hαβ⟩ := limit.2.2 α hα
  obtain_dep ⟨T,rankT⟩ := ZF.v_exists_l I Z (limit.1.mem hβ)
  have hxT := (ZF.v_unfold_l I Z rankT x).mpr ⟨α,B,hαβ,rankB,sub⟩
  exact fe_ground_transitive_cover_l hZFC hω rank carrier order generic above regular strong hE e inj full quot iso
    (ZF.v_mem_l I Z rankT rank hβ) (v_transitive_l I rankT) (e x) ((image_member_l e inj full).mpr hxT)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullExtensionGround

section _merged_1_FullP
/-! # 上方全平稳塔的实际共同传递模型 P

从原始可测性与真实全塔泛型直接构造扩张内的集合 P。它是原始塔
V_{J(m)} 的实际坍塌，满足 ZFC，序数高度为 check(m)，并包含整个地面 V_m。
输出同时保留实际内部商与坍塌图，供后续有界泛型和下方塔比较使用。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω rank carrier order generic

/-- O10 的实际构造入口；无需另供良基性、固定高度或地面覆盖证明。 -/
theorem fe_extension_p_l (measurable : Measurable_d I m) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ U, E.TransitiveSet U ∧ E.MemberSubset (e V) U ∧
        (∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m)) ∧
        ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l U nU).Models ZFC ∧
          ∃ A q C L f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wc_iso_d C L U f := by
  have O := ft_order_l Z carrier order
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  obtain_dep ⟨e,inj,full,ground,A,q,C,L,U,f,quot,iso,nU,model⟩ :=
    fe_extension_model_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1
      (ft_jonsson_measurable_l hZFC hω measurable) O
  have hE := preserves_zf_l O Z generic
  refine_pack ⟨e,inj,full,ground,U,iso.transitive,?_,
    fe_p_height_l hZFC hω rank carrier order generic hE e inj full quot iso measurable,
    nU,model,A,q,C,L,f,quot,iso⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (full V y).mp hy
  exact fe_ground_cover_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1 hE e inj full quot iso hx

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullP
