import YesMetaZFC.SetTheory.Stationary.FullSeedGeneric
import YesMetaZFC.SetTheory.Stationary.FullSeedCollapse
import YesMetaZFC.SetTheory.Notation

/-! # 原始塔内部的有界泛型分离

沿种子坍塌图 F 回拉副本 a 的并集，得到 J``⋃a。测试该回拉集是否属于
J(a)，恰好判别 a∈G。这个判据是塔内部的真实公式，可在地面有界集合的
副本上执行分离；分离结果仍有同一个低秩界。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Fg_trace_d / fg_trace_m (F a s) in M :=
  ⟪∀ v, v ∈ s ↔ ∃ y z, st_entry(v, y, F) ∧ y ∈ z ∧ z ∈ a⟫

set_predicate Fg_selected_d / fg_selected_m (F a) in M :=
  ⟪∃ r s, st_entry(r, a, F) ∧ Fg_trace_d(F, a, s) ∧ s ∈ r⟫

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
include carrier order generic

theorem Ft_copy_d.entry_l {F p q : (N).Domain} {x : M.Domain}
    (image : Ft_image_d Z order generic x p) (copy : Ft_copy_d hZFC order generic F x q) :
    Rd_entry_d (M := N) p q F := by
  obtain_dep ⟨r,jr,edge⟩ := copy
  exact (ft_image_eq_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) jr image).mpr rfl ▸ edge

include hω rank

theorem fg_trace_seed_l {T a X : M.Domain} (transT : M.TransitiveSet T) (ha : M.mem a T)
    (union : M.IsUnionOf X a) {s t : Ft_rep_m I G} {B F q : (N).Domain}
    (seed : Ft_seed_d I T s) (transB : (N).TransitiveSet B)
    (iso : Mc_iso_d (ft_class_l Z order generic s) B F)
    (copy : Ft_copy_d hZFC order generic F a q) (trace : Ft_seed_d I X t) :
    Fg_trace_d (M := N) F q (ft_class_l Z order generic t) := by
  obtain_dep ⟨total,_,pred⟩ := ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB iso
  intro v
  constructor
  · intro hv
    obtain_dep ⟨x,hx,image⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic trace v).mp hv
    obtain_dep ⟨z,za,xz⟩ := (union x).mp hx
    have hz := transT a ha z za
    obtain_dep ⟨y,_,xy⟩ := total x (transT z hz x xz)
    obtain_dep ⟨w,_,zw⟩ := total z hz
    exact ⟨y,w,xy.entry_l hZFC carrier order generic image,
      (pred z w zw y).mpr ⟨x,xz,xy⟩,(pred a q copy w).mpr ⟨z,za,zw⟩⟩
  · rintro ⟨y,z,vy,yz,zq⟩
    obtain_dep ⟨b,ba,bz⟩ := (pred a q copy z).mp zq
    obtain_dep ⟨x,xb,r,image,ry⟩ := (pred b z bz y).mp yz
    have eq := iso.injective v r y vy ry
    exact (ft_seed_exact_l hZFC hω rank carrier order generic trace v).mpr
      ⟨x,(union x).mpr ⟨b,ba,xb⟩,eq.symm ▸ image⟩

/-- 坍塌图上的纯内部判据恰好识别原来的泛型谓词。 -/
theorem fg_selected_generic_l {T a : M.Domain} (transT : M.TransitiveSet T)
    (ha : M.mem a T) (condition : M.mem a P) {s : Ft_rep_m I G} {B F q : (N).Domain}
    (seed : Ft_seed_d I T s) (transB : (N).TransitiveSet B)
    (iso : Mc_iso_d (ft_class_l Z order generic s) B F)
    (copy : Ft_copy_d hZFC order generic F a q) : Fg_selected_d (M := N) F q ↔ G a := by
  obtain_dep ⟨X,union⟩ := KP.exists_union (ZF.modelsKP Z) a
  have sub : M.MemberSubset X T := by
    intro x hx
    obtain_dep ⟨z,za,xz⟩ := (union x).mp hx
    exact transT z (transT a ha z za) x xz
  obtain_dep ⟨t,_,_,trace⟩ := ft_seed_rep_l I Z s.generic s.union (fun x hx => seed.1 x (sub x hx))
  have read := fg_trace_seed_l hZFC hω rank carrier order generic transT ha union seed transB iso copy trace
  obtain_dep ⟨r,image,rq⟩ := copy
  constructor
  · rintro ⟨r',t',edge,ht,member⟩
    have er := iso.injective r' r q edge rq
    have et := NZ.1.eq_of_same_members t' (ft_class_l Z order generic t) (fun v => (ht v).trans (read v).symm)
    exact (ft_seed_generic_l Z order generic condition union trace image).mp (er ▸ et ▸ member)
  · intro hG
    exact ⟨r,ft_class_l Z order generic t,rq,read,
      (ft_seed_generic_l Z order generic condition union trace image).mpr hG⟩

/-- 在一个地面集合的副本上实际分离泛型迹；所有成员仍用同一坍塌图读取。 -/
theorem ft_generic_separation_l {T D : M.Domain} (transT : M.TransitiveSet T)
    (hD : M.mem D T) (conditions : M.MemberSubset D P)
    {s : Ft_rep_m I G} {B F d : (N).Domain}
    (seed : Ft_seed_d I T s) (transB : (N).TransitiveSet B)
    (iso : Mc_iso_d (ft_class_l Z order generic s) B F)
    (copy : Ft_copy_d hZFC order generic F D d) : ∃ g, (N).MemberSubset g d ∧
      ∀ p, (N).mem p g ↔ ∃ a, M.mem a D ∧ G a ∧ Ft_copy_d hZFC order generic F a p := by
  let ρ : Env (N) 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : UnarySchema 1 := {code := closedₛ fg_selected_m (.bound 1) .newest}
  obtain_dep ⟨g,spec⟩ := ZF.separation_exists_d NZ φ ρ d
  have read p : (N).mem p g ↔ (N).mem p d ∧ Fg_selected_d (M := N) F p :=
    (spec p).trans (and_congr_right fun _ => readₛ fg_selected_sat_l NZ.1 (ρ.push p) (.bound 1) .newest)
  have pred := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB iso).2.2
  refine ⟨g,fun p hp => ((read p).mp hp).1,fun p => ?_⟩
  constructor
  · intro hp
    obtain_dep ⟨pd,selected⟩ := (read p).mp hp
    obtain_dep ⟨a,ha,ap⟩ := (pred D d copy p).mp pd
    exact ⟨a,ha,(fg_selected_generic_l hZFC hω rank carrier order generic transT
      (transT D hD a ha) (conditions a ha) seed transB iso ap).mp selected,ap⟩
  · rintro ⟨a,ha,hG,ap⟩
    exact (read p).mpr ⟨(pred D d copy p).mpr ⟨a,ha,ap⟩,
      (fg_selected_generic_l hZFC hω rank carrier order generic transT
        (transT D hD a ha) (conditions a ha) seed transB iso ap).mpr hG⟩

end YesMetaZFC.SetTheory.Stationary
