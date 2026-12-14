import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderIndex
import YesMetaZFC.SetTheory.Ideal.ClubBinary

/-! # 正则目标下的闭支撑构成闭无界系统

一次二元闭包保证两点有共同投影源，另一次按原片段的编号从每个
非空纤维选出一个坐标。对两条 club 与编号界以上的尾段取交即可。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A H μ α β γ x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open Ideal
variable (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
include hw wt reg

section
variable (a : Extensional M)

private set_predicate Dj_join_coords_d / dj_join_coords_m (κ j x y z) in M using a :=
  ⟪∃ p q, (Fn0_d(κ,κ,p) ∧ ∃ P, rd_entry0_sat_l(p,P,j) ∧ rd_entry0_sat_l(z,x,P)) ∧
    Fn0_d(κ,κ,q) ∧ ∃ Q, rd_entry0_sat_l(q,Q,j) ∧ rd_entry0_sat_l(z,y,Q)⟫

private set_predicate Dj_choose_image_d / dj_choose_image_m (θ f j a i y) in M using a :=
  ⟪∀ R S, rd_entry0_sat_l(R,a,f) → rd_entry0_sat_l(R,S,j) →
    (∃ z ∈ θ, rd_entry0_sat_l(i,z,S)) → rd_entry0_sat_l(i,y,S)⟫
end

namespace Dj_region_map_d
variable (r : Dj_region_map_d k ω κ X θ Y j)
include r

private theoremₛ joint_club_l :
    ∃ D, Oc_club_d θ D ∧ ∀ α, M.mem α D → Dj_directed_d κ α j := by
  let φ : BinarySchema 3 := ⟨closedₛ dj_join_coords_m (.bound 3) (.bound 4)
    (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => j),fun _ => κ⟩
  have read i x y : φ.denote (ρ.push i) x y ↔ Dj_join_coords_d κ j i x y :=
    readₛ dj_join_coords_sat_l Z.1 ..
  obtain_dep ⟨D,cd,all⟩ := oc_binary_club_l C hw wt reg φ ρ (by
    intro i it x xt
    obtain_dep ⟨z,p,q,zt,zp,zq⟩ := r.directed_l C hw it xt
    exact ⟨z,zt,(read i x z).mpr ⟨p,q,zp,zq⟩⟩)
  refine ⟨D,cd,fun α ad i x ia xa => ?_⟩
  obtain_dep ⟨z,za,hit⟩ := all α ad i ia x xa
  obtain_dep ⟨p,q,zp,zq⟩ := (read i x z).mp hit
  exact ⟨z,p,q,za,zp,zq⟩

private theoremₛ fiber_club_l (mt : M.mem μ θ) (size : M.CardinalLessOrEqual I X μ) :
    ∃ D, Oc_club_d θ D ∧ ∀ α, M.mem α D → M.mem μ α ∧ Dj_closed_d θ j α := by
  obtain_dep ⟨f,num⟩ := size
  let φ : BinarySchema 4 := ⟨closedₛ dj_choose_image_m (.bound 3) (.bound 4) (.bound 5)
    (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases θ (Fin.cases f (fun _ => j)),fun _ => θ⟩
  have read a i y : φ.denote (ρ.push a) i y ↔ Dj_choose_image_d θ f j a i y :=
    readₛ dj_choose_image_sat_l Z.1 ..
  obtain_dep ⟨D,cd,all⟩ := oc_binary_club_l C hw wt reg φ ρ (by
    intro a _ i _
    by_cases hit : ∃ R S, Rd_entry_d R a f ∧ Rd_entry_d R S j ∧ ∃ y, M.mem y θ ∧ Rd_entry_d i y S
    · obtain_dep ⟨R,S,ra,rs,y,yt,iy⟩ := hit
      refine ⟨y,yt,(read a i y).mpr (fun P Q pa pq _ => ?_)⟩
      obtain rfl := num.2 R P a ra pa
      exact r.inject.1.1.2 R S Q rs pq ▸ iy
    · exact ⟨μ,mt,(read a i μ).mpr fun R S ra rs ex => (hit ⟨R,S,ra,rs,ex⟩).elim⟩)
  obtain_dep ⟨E,ce,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal mt
  obtain_dep ⟨H,ch,both⟩ := oc_inter_club_l I Z hw wt reg cd ce
  refine ⟨H,ch,fun α ah => ?_⟩
  obtain ⟨ad,ae⟩ := (both α).mp ah
  have ma := ((tail α).mp ae).2
  refine ⟨ma,fun R S i rs ia ex => ?_⟩
  obtain_dep ⟨a,am,ra⟩ := num.1.2.2 R (r.inject.1.input_mem_of_pairMember rs)
  have aa := (reg.isCardinal.1.mem (ch.1.1 α ah)).transitive μ ma a am
  obtain_dep ⟨y,ya,sat⟩ := all α ad a aa i ia
  exact ⟨y,ya,(read a i y).mp sat R S ra rs ex⟩

theoremₛ club_l (mt size) (wf : Dj_long_wf_d k ω κ j θ) :
    Dj_closed_support_d k ω κ X θ Y j θ ∧
    ∃ H, Oc_club_d θ H ∧ ∀ α, M.mem α H → Dj_closed_support_d k ω κ X θ Y j α := by
  have full : Dj_long_d k ω κ X θ Y j θ :=
    ⟨⟨r,fun _ h => h,⟨μ,mt⟩,r.directed_l C hw⟩,wf⟩
  obtain_dep ⟨D,cd,joint⟩ := r.joint_club_l C hw wt reg
  obtain_dep ⟨E,ce,closed⟩ := r.fiber_club_l C hw wt reg mt size
  obtain_dep ⟨H,ch,inter⟩ := oc_inter_club_l I Z hw wt reg cd ce
  refine ⟨⟨full,reg.isCardinal.1,fun _ _ _ _ _ h => h⟩,H,ch,fun α ah => ?_⟩
  obtain ⟨ad,ae⟩ := (inter α).mp ah
  obtain ⟨ma,cl⟩ := closed α ae
  have at' := ch.1.1 α ah
  exact ⟨full.restrict_l C (reg.isCardinal.1.transitive α at') ⟨μ,ma⟩ (joint α ad),
    reg.isCardinal.1.mem at',cl⟩

end Dj_region_map_d

end YesMetaZFC.SetTheory.InnerModel
