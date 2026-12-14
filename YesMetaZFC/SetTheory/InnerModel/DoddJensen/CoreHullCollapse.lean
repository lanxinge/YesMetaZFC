import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRecovery
import YesMetaZFC.Model.SetTheory.LevyReflection.InnerImage

/-! # K 的反射层在背景中取初等壳

对整个外部壳只用一次凝聚。原像的每个元素都在 K 中，原像载体本身
可以是外部集合。反射单射存在性还会把 K 中的大小界一并拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain}
section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw

theoremₛ dj_core_omega_l : D.IsOmega o := by
  have im := dj_core_inner_l Z ω
  obtainₛ u,hu := ⟪ωₛ[D]⟫ via W
  have eq : u = o := Subtype.ext (KP.kp_omega_image_eq_l l k e im.inj im.full hu hw)
  exact eq ▸ hu

theoremₛ Dj_basis_d.absolute_l {θ A : D.Domain}
    (h : Dj_basis_d l o θ A) : Dj_basis_d k ω θ.val A.val := by
  have im := dj_core_inner_l Z ω
  have ho := dj_core_omega_l Z hw
  intro s
  constructor
  · intro sa
    let x : D.Domain := ⟨s,A.property.transitive_l Z sa⟩
    exact (im.dj_short_l W Z ho hw).mp ((h x).mp sa)
  · intro short
    let x : D.Domain := ⟨s,dj_core_of_single_l Z (.inr ⟨s,short.mouse_l,dj_mouse_construct_self_l Z s⟩)⟩
    exact (h x).mpr ((im.dj_short_l W Z ho hw).mpr short)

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
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw

local_alias "queries" => ([⟨2,dj_description_m .newest (.bound 1),by simp -implicitDefEqProofs⟩,
   ⟨3,dj_basis_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩,
   ⟨2,Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1),by simp -implicitDefEqProofs⟩] : List Lr_formula)

def Dj_hull_reflect_d {N : Structure.{u}} (V : N.Domain) : Prop :=
  ∀ q ∈ queries, Lr_reflect_d q.2.val V

variable {d V S : D.Domain} (tv : D.TransitiveSet V)
  (src : Smem_d I c B R) (dst : Smem_d J d V S)
  (map : Smap_d I ω c d.val B V.val j)
  (refl : Dj_hull_reflect_d V)
  (h : Lr_map_d k ω B j [])
local_alias "N" => rt_model_l B h.ne_l
local_alias "p" => (KPi.models_iff_l.mp h.native).1
local_alias "w" => (⟨ω,h.omega⟩ : N.Domain)
local_alias "im" => dj_core_inner_l Z ω
include tv src dst map refl h

theoremₛ dj_hull_recovery_l : ∀ x, M.mem x B → Dj_core_d k ω x := by
  have ho := dj_core_omega_l Z hw
  have val (x : N.Domain) : ∃ y : D.Domain, Rd_entry_d x.val y.val j := by
    obtain_dep ⟨y,yv,xy⟩ := map.1.1.2.2 x.val x.property
    exact ⟨⟨y,V.property.transitive_l Z yv⟩,xy⟩
  intro x xb
  let u : N.Domain := ⟨x,xb⟩
  obtain_dep ⟨y,xy⟩ := val u
  let ρ : Env N 2 := ⟨Fin.cases w (fun _ => u),fun _ => w⟩
  let η : Env D 2 := ⟨Fin.cases o (fun _ => y),fun _ => o⟩
  have eq := map.inner_sat_l e im.inj im.full W Z (o := o) hw tv src dst h.ne_l
    (dj_description_m .newest (.bound 1)) (by simp -implicitDefEqProofs)
    (refl _ (List.mem_cons_self ..)) ρ η (Fin.cases (h.omega_l Z hw) (fun _ => xy))
  have desc : Dj_description_d p w u :=
    (dj_description_sat_l p ρ .newest (.bound 1)).mp (eq.mpr
      ((dj_description_sat_l l η .newest (.bound 1)).mpr
        (dj_description_l (dj_core_zfc_l C hw) ho (dj_core_internal_l Z hw ho y))))
  obtain_dep ⟨r,a,lim,basis,ex⟩ := desc
  obtain_dep ⟨t,rt⟩ := val r
  obtain_dep ⟨A,aj⟩ := val a
  let σ : Env N 3 := ⟨Fin.cases w (Fin.cases r (fun _ => a)),fun _ => w⟩
  let τ : Env D 3 := ⟨Fin.cases o (Fin.cases t (fun _ => A)),fun _ => o⟩
  have eq' := map.inner_sat_l e im.inj im.full W Z (o := o) hw tv src dst h.ne_l
    (dj_basis_m .newest (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs)
    (refl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) σ τ
    (Fin.cases (h.omega_l Z hw) (Fin.cases rt (fun _ => aj)))
  have outer : Dj_basis_d l o t A := (dj_basis_sat_l l τ .newest (.bound 1) (.bound 2)).mp
    (eq'.mp ((dj_basis_sat_l p σ .newest (.bound 1) (.bound 2)).mpr basis))
  exact ex.core_l C hw h lim (outer.absolute_l Z hw) aj

theoremₛ dj_hull_size_l {x a} {y b : D.Domain}
    (xy : Rd_entry_d x y.val j) (ab : Rd_entry_d a b.val j)
    (sm : D.CardinalLessOrEqual J y b) : Dj_small_d k ω a x := by
  let u : N.Domain := ⟨x,h.src_l xy⟩
  let r : N.Domain := ⟨a,h.src_l ab⟩
  let ρ : Env N 2 := ⟨Fin.cases u (fun _ => r),fun _ => u⟩
  let η : Env D 2 := ⟨Fin.cases y (fun _ => b),fun _ => y⟩
  have eq := map.inner_sat_l e im.inj im.full W Z (o := o) hw tv src dst h.ne_l
    (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1)) (by simp -implicitDefEqProofs)
    (refl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    ρ η (Fin.cases xy (fun _ => ab))
  have low : N.CardinalLessOrEqual (kp_pair_l p) u r :=
    (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l p) p.1 ρ .newest (.bound 1)).mp
      (eq.mpr ((Formula.satisfies_cardinalLessOrEqual_iff J W.1 η .newest (.bound 1)).mpr sm))
  have core := dj_hull_recovery_l C hw tv src dst map refl h
  obtain_dep ⟨f,fn⟩ := low
  exact ⟨core x u.property,f.val,core f.val f.property,
    KP.kp_injection_image_l p k Subtype.val (fun _ _ h => Subtype.ext h)
      (rt_model_full_l h.trans h.ne_l) fn⟩

omit tv src dst map refl h in
theoremₛ dj_hull_layer_l (A : D.Domain) (Φ : List Lr_formula) :
    ∃ (V d S : D.Domain) (m : Smem_d J d V S), D.mem A V ∧ D.TransitiveSet V ∧
      (∀ x, D.mem x V → ∀ y, D.MemberSubset y x → D.mem y V) ∧
      (smdl_structure_l J (R := S) m.1.2.1).Models KP ∧ Dj_hull_reflect_d V ∧
      ∀ q ∈ Φ, Lr_reflect_d q.2.val V := by
  have ho := dj_core_omega_l Z hw
  obtain_dep ⟨θ,H,rank,lim,wt,hh,ah,reflect⟩ :=
    ZFC.lr_hereditary_l (dj_core_zfc_l C hw) ho (queries ++ Φ) A
  obtain_dep ⟨b,T,m⟩ := smdl_membership_l J W ⟨A,ah⟩
  exact ⟨H,b,T,m,ah,v_transitive_l J rank,fun _ => ZF.h_subsets_l J W lim hh,
    mh_h_kp_l (dj_core_zfc_l C hw) ho lim wt hh m,fun q hq => reflect q (List.mem_append_left _ hq),
    fun q hq => reflect q (List.mem_append_right _ hq)⟩

end YesMetaZFC.SetTheory.InnerModel
