import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion
import YesMetaZFC.SetTheory.Collapse.Cardinality

/-! # R1a 所需的地面壳在整体坍塌中逐点取回检查值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G

include hw woodin rank carrier in
theorem ct_seed_collapse_l
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
    {T : M.Domain} (tV : M.mem T V) (trans : M.TransitiveSet T) :
    let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
    ∃ s B F u : (N).Domain, (N).TransitiveSet B ∧ Mc_iso_d s B F ∧ π B = e T ∧
      Ft_image_d Z order generic ω u ∧ (N).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZN)) B u ∧
      (∀ x, M.mem x T → ∃ r, Ft_copy_d zC order generic F x r ∧ π r = e x) ∧
      ∀ a, M.mem a P → M.IsUnionOf T a → ∀ jₐ, Ft_image_d Z order generic a jₐ →
        ((N).mem s jₐ ↔ G a) := by
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  let refines := Ct_carrier_d.refines_l I carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank refines order generic)
  have d₀ := woodin
  obtain_dep ⟨_,_,_,_,regδ,_,_,_⟩ := d₀
  obtain_dep ⟨v,u,seed,iu,⟨j,inj⟩,members,select⟩ := ct_generic_seed_l zC hw regδ.isLimitOrdinal rank carrier order generic tV
  let s := ft_class_l Z order generic v
  obtain_dep ⟨B,F,trB,iso,total,onto,read⟩ := ft_seed_copy_l zC hw rank order generic refines seed trans
  obtain_dep ⟨t,it⟩ := ft_image_total_l Z order generic T
  obtain_dep ⟨θ,W,jW,dθ,reg,rW,image,ht,_⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic t t
  obtain_dep ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic
    e ei ef ground dθ reg rW image
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have points (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := refines.valid a (generic.proper a ha).1
    exact stat.2.2.1
  have tW := (ft_image_member_l Z order generic points it image).mp ht
  obtain_dep ⟨d,gd⟩ := generic.inhabited
  obtain_dep ⟨dV,D,S,unD,_⟩ := (refines.valid d (generic.proper d gd).1)
  have dW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) d dV
  obtain_dep ⟨H,h,reads⟩ := ct_constant_table_l zC order generic e ZE ei ef reg.isLimitOrdinal rW tW dW gd unD qu is
  have trace x y (xy : Rd_entry_d (e x) y H) : ∃ p, Ft_image_d Z order generic x p ∧ π p = y := by
    obtain_dep ⟨p,ip,py⟩ := reads x y xy
    exact ⟨p,ip,(copies p).unique_l zC order generic e ZE
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fun p hp => (fw p hp).imp fun _ hx => hx.2,bk,py⟩⟩
  have h' : Fn0_d (e T) (π s) H := h.retarget_l (fun {x y} xy => by
    obtain ⟨n,hn,rfl⟩ := (ef T x).mp (h.bound_l xy).1
    obtain ⟨p,ip,rfl⟩ := trace n y xy
    exact (pf s _).mpr ⟨p,(members p).mpr ⟨n,hn,ip⟩,rfl⟩)
  have fE := (fe_fn_image_l ZN.1 ZE.1 π pi pf s B F).mp iso.function
  obtain_dep ⟨K,k⟩ := cp0_exists_l (ZF.modelsKP ZE) h' fE
  have entries p r : Rd_entry_d p r F ↔ Rd_entry_d (π p) (π r) (π F) := by
    let ρ : Env (N) 3 := ⟨fun i => [p,r,F].get i,fun _ => F⟩
    exact (rd_entry0_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l π pi pf (rd_entry0_delta_l ..) ρ).trans (rd_entry0_sat_l ZE.1 _ _ _ _))
  have row x (hx : M.mem x T) y :
      Rd_entry_d (e x) y K ↔ ∃ r, Ft_copy_d zC order generic F x r ∧ π r = y := by
    obtain_dep ⟨a,_,xa⟩ := h'.2.1 (e x) ((image_member_l e ei ef).mpr hx)
    obtain ⟨p,ip,rfl⟩ := trace x a xa
    constructor
    · intro xy
      have py := (k.value_l h' fE xa).mp xy
      have yB := (fE.bound_l py).2
      obtain ⟨r,_,rfl⟩ := (pf B y).mp yB
      exact ⟨r,⟨p,ip,(entries p r).mpr py⟩,rfl⟩
    · rintro ⟨r,⟨u,iu,ur⟩,rfl⟩
      have eq := (ft_image_eq_l Z order generic points iu ip).mpr rfl
      exact (k.value_l h' fE xa).mpr ((entries p r).mp (eq ▸ ur))
  have eqn a y (ay : Rd_entry_d a y K) x : (E).mem x y ↔ ∃ b, (E).mem b a ∧ Rd_entry_d b x K := by
    obtain ⟨n,hn,rfl⟩ := (ef T a).mp (k.1.bound_l ay).1
    obtain ⟨p,ip,rfl⟩ := (row n hn y).mp ay
    constructor
    · intro xy
      obtain ⟨q,qp,rfl⟩ := (pf p x).mp xy
      obtain_dep ⟨m,mn,mq⟩ := (read n p ip q).mp qp
      exact ⟨e m,(image_member_l e ei ef).mpr mn,(row m (trans n hn m mn) _).mpr ⟨q,mq,rfl⟩⟩
    · rintro ⟨b,bn,bx⟩
      obtain ⟨m,mn,rfl⟩ := (ef n b).mp bn
      obtain ⟨q,mq,rfl⟩ := (row m (trans n hn m mn) x).mp bx
      exact (pf p _).mpr ⟨q,(read n p ip q).mpr ⟨m,mn,mq⟩,rfl⟩
  have trE : (E).TransitiveSet (e T) := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := (ef T a).mp ha
    obtain ⟨d,hd,rfl⟩ := (ef c b).mp hb
    exact (image_member_l e ei ef).mpr (trans c hc d hd)
  have fixed x (hx : M.mem x T) r (xr : Ft_copy_d zC order generic F x r) : π r = e x :=
    fe_recursion_identity_l ZE trE k.1 eqn _ _ ((row x hx _).mpr ⟨r,xr,rfl⟩)
  obtain_dep ⟨g,inv⟩ := ZF.exists_inverseBijection ZN (kp_pair_l (ZF.modelsKP ZN))
    (iso.bijection_l (ZF.modelsKP ZN))
  have small := ZF.exists_compositionInjection ZN (kp_pair_l (ZF.modelsKP ZN)) inv.1 inj
  refine_pack ⟨s,B,F,u,trB,iso,?_,iu,small,?_,select⟩
  · apply ZE.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨r,rB,rfl⟩ := (pf B y).mp hy
      obtain_dep ⟨x,hx,xr⟩ := onto r rB
      exact (fixed x hx r xr).symm ▸ (image_member_l e ei ef).mpr hx
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (ef T y).mp hy
      obtain_dep ⟨r,rB,xr⟩ := total x hx
      exact (pf B _).mpr ⟨r,rB,fixed x hx r xr⟩
  · intro x hx
    obtain_dep ⟨y,_,xy⟩ := k.1.2.1 (e x) ((image_member_l e ei ef).mpr hx)
    obtain_dep ⟨r,xr,_⟩ := (row x hx y).mp xy
    exact ⟨r,xr,fixed x hx r xr⟩

end YesMetaZFC.SetTheory.Stationary
