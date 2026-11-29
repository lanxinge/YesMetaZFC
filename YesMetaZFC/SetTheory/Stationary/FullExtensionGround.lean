import YesMetaZFC.SetTheory.Stationary.FullGroundTable
import YesMetaZFC.SetTheory.Stationary.FullGroundCover
import YesMetaZFC.SetTheory.Stationary.FullPCorrespondence
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion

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
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
variable (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L U f : E.Domain} (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  (iso : Wc_iso_d C L U f)
include hω rank carrier order generic measurable hE inj full quot iso

/-- 传递地面小集上的实际复合图满足完整成员递归，因而逐点恒等。 -/
theorem fe_ground_copy_identity_l {T : M.Domain} (hT : M.mem T V)
    (transT : M.TransitiveSet T) {W : (N).Domain} (hW : Ft_image_d Z order generic V W)
    {s : Ft_rep_m I G} {B F : (N).Domain} (seed : Ft_seed_d I T s)
    (hsW : (N).mem (ft_class_l Z order generic s) W) (hBW : (N).mem B W) (hFW : (N).mem F W)
    (transB : (N).TransitiveSet B) (mc : Mc_iso_d (ft_class_l Z order generic s) B F) :
    ∀ a p x, M.mem a T → Ft_copy_d hZFC order generic F a p →
      Fe_collapse_d Z order generic e V q f p x → x = e a := by
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  have limit := fj.2.2.1.isLimitOrdinal
  obtain ⟨k,hk⟩ := ft_image_total_l Z order generic m
  have transW := (ft_rank_model_l hZFC hω rank carrier order generic measurable hk hW).2.1
  have pred := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB mc).2.2
  obtain ⟨S',_,sS⟩ := fe_collapse_forward_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic quot iso hW hsW
  obtain ⟨B',hB',bB⟩ := fe_collapse_forward_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic quot iso hW hBW
  obtain ⟨F',_,fF⟩ := fe_collapse_forward_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic quot iso hW hFW
  have fnF := (Fe_collapse_d.function_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic
    quot iso hW transW hE.1 sS bB fF).mp mc.function
  obtain ⟨H,fnH,readH⟩ := fe_ground_image_map_l hZFC hω limit rank carrier order generic hE e inj full quot hT transT
  obtain ⟨J,compJ⟩ := cp0_exists_l (ZF.modelsKP hE) fnH iso.function
  have readJ x (hx : M.mem x T) y (xy : Rd_entry_d (e x) y J) :
      ∃ p, Ft_image_d Z order generic x p ∧ Fe_collapse_d Z order generic e V q f p y := by
    obtain ⟨D,_,xD⟩ := fnH.2.1 (e x) ((image_member_l e inj full).mpr hx)
    obtain ⟨p,image,pD⟩ := readH x hx D xD
    exact ⟨p,image,D,pD,(compJ.value_l fnH iso.function xD).mp xy⟩
  have fnJ : Fn0_d (e T) S' J := compJ.1.retarget_l (fun {a} {y} ay => by
    obtain ⟨x,hx,rfl⟩ := (full T a).mp (compJ.1.bound_l ay).1
    obtain ⟨p,image,py⟩ := readJ x hx y ay
    exact (py.member_l Z order generic quot iso sS).mp
      ((ft_seed_exact_l hZFC hω rank carrier order generic seed p).mpr ⟨x,hx,image⟩))
  obtain ⟨K,compK⟩ := cp0_exists_l (ZF.modelsKP hE) fnJ fnF
  have readK x (hx : M.mem x T) y : Rd_entry_d (e x) y K ↔
      ∃ p, Ft_copy_d hZFC order generic F x p ∧ Fe_collapse_d Z order generic e V q f p y := by
    obtain ⟨a,_,xa⟩ := fnJ.2.1 (e x) ((image_member_l e inj full).mpr hx)
    obtain ⟨r,image,ra⟩ := readJ x hx a xa
    constructor
    · intro xy
      obtain ⟨p,_,py⟩ := fe_collapse_backward_l Z order generic quot iso carrier hW
        (iso.transitive B' hB' y (compK.1.bound_l xy).2)
      have rp := (Fe_collapse_d.entry_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic
        quot iso hW transW hE.1 ra py fF).mpr ((compK.value_l fnJ fnF xa).mp xy)
      exact ⟨p,⟨r,image,rp⟩,py⟩
    · rintro ⟨p,⟨r',image',rp⟩,py⟩
      have eq := (ft_image_eq_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) image' image).mpr rfl
      exact (compK.value_l fnJ fnF xa).mpr
        ((Fe_collapse_d.entry_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1 rank carrier order generic
          quot iso hW transW hE.1 ra py fF).mp (eq ▸ rp))
  have equation a x (ax : Rd_entry_d a x K) y : E.mem y x ↔ ∃ b, E.mem b a ∧ Rd_entry_d b y K := by
    obtain ⟨z,hz,rfl⟩ := (full T a).mp (compK.1.bound_l ax).1
    obtain ⟨p,copy,px⟩ := (readK z hz x).mp ax
    constructor
    · intro yx
      obtain ⟨r,rp,ry⟩ := (px.predecessors_l Z order generic quot iso carrier hW y).mp yx
      obtain ⟨w,wz,copyw⟩ := (pred z p copy r).mp rp
      exact ⟨e w,(image_member_l e inj full).mpr wz,
        (readK w (transT z hz w wz) y).mpr ⟨r,copyw,ry⟩⟩
    · rintro ⟨b,bz,by'⟩
      obtain ⟨w,wz,rfl⟩ := (full z b).mp bz
      obtain ⟨r,copyw,ry⟩ := (readK w (transT z hz w wz) y).mp by'
      exact (ry.member_l Z order generic quot iso px).mp ((pred z p copy r).mpr ⟨w,wz,copyw⟩)
  have transE : E.TransitiveSet (e T) := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (full T a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full x b).mp hb
    exact (full T (e y)).mpr ⟨y,transT x hx y hy,rfl⟩
  intro a p x ha copy value
  exact fe_recursion_identity_l hE transE compK.1 equation (e a) x
    ((readK a ha x).mpr ⟨p,copy,value⟩)

/-- 真实种子坍塌图的全部像在最终坍塌中逐点成为地面对象。 -/
theorem fe_ground_transitive_cover_l {T : M.Domain} (hT : M.mem T V)
    (transT : M.TransitiveSet T) : E.MemberSubset (e T) U := by
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  obtain ⟨k,W,hk,hW,_,transW,_,_⟩ := ft_rank_model_exists_l hZFC hω rank carrier order generic measurable
  obtain ⟨s,B,F,seed,hsW,hBW,hFW,transB,mc⟩ :=
    ft_ground_transitive_collapse_l hZFC hω rank carrier order generic measurable hk hW hT transT
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (full T x).mp hx
  obtain ⟨p,hp,copy⟩ := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB mc).1 a ha
  obtain ⟨y,hy,value⟩ := fe_collapse_forward_l hZFC hω fj.2.1 fj.2.2.1 fj.2.2.2.1
    rank carrier order generic quot iso hW (transW B hBW p hp)
  exact fe_ground_copy_identity_l hZFC hω rank carrier order generic measurable hE e inj full quot iso
    hT transT hW seed hsW hBW hFW transB mc a p y ha copy value ▸ hy

/-- 每个地面 V_m 元素的真实 check 像属于同一个已经构造的 P。 -/
theorem fe_ground_cover_l {x : M.Domain} (hx : M.mem x V) : E.mem (e x) U := by
  have limit := (measurable.regular_l I Z).isLimitOrdinal
  obtain ⟨α,B,hα,rankB,sub⟩ := (ZF.v_unfold_l I Z rank x).mp hx
  obtain ⟨β,hβ,hαβ⟩ := limit.2.2 α hα
  obtain ⟨T,rankT⟩ := ZF.v_exists_l I Z (limit.1.mem hβ)
  have hxT := (ZF.v_unfold_l I Z rankT x).mpr ⟨α,B,hαβ,rankB,sub⟩
  exact fe_ground_transitive_cover_l hZFC hω rank carrier order generic measurable hE e inj full quot iso
    (ZF.v_mem_l I Z rankT rank hβ) (v_transitive_l I rankT) (e x) ((image_member_l e inj full).mpr hxT)

end YesMetaZFC.SetTheory.Stationary
