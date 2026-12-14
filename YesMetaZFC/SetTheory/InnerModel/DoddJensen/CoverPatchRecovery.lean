import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchAlgebra

/-! # 把任意内部有限步的低码外逸压为一次关系合成

只要每个实际参数都能和所测域同处于一张小表，就可从传递集编码
恢复遗漏子集。没有假定构造长度外部有限，也没有在 H 内收集整族解释。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ H Y Ω R D B X : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "Good" => Dj_patch_d H Y Ω

section
variable (host : Dj_host_d κ H) (alg : Rj_algebra_d κ H Good)
  (dh : M.mem D H)
  (joint : ∀ r, M.mem r H → ∃ W, M.mem W Ω ∧ M.MemberSubset D W ∧ M.mem r W)
include Z host alg dh joint

theoremₛ Rj_chart_m.patch_recover_l (c : Rj_chart_m H Good B)
    (xb : M.mem X B) (xd : M.MemberSubset X D) : M.mem X H := by
  obtain_dep ⟨r,rh,rx⟩ := c.onto X xb
  obtain_dep ⟨W,wΩ,dw,rw⟩ := joint r rh
  obtain_dep ⟨P,gp,read⟩ := (c.old.flip_l alg).comp_l alg c.member
  obtain_dep ⟨T,th,table⟩ := gp.2 W wΩ
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases r (fun _ => T), fun _ => r⟩
  have sat x : φ.denote ρ x ↔ Rd_entry_d x r T := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨_,_,oa,lev⟩ := host.2
  obtain_dep ⟨V,vh,sep⟩ := ja_separation_l Z oa lev dh φ ρ (Fin.cases rh (fun _ => th))
  suffices V = X from this ▸ vh
  apply Z.1.eq_of_same_members
  intro x
  refine (sep x).trans ⟨?_,fun xx => ⟨xd x xx,?_⟩⟩
  · rintro ⟨d,val⟩
    have edge := (table x (dw x d) r rw).mp ((sat x).mp val)
    obtain_dep ⟨_,_,z,mem⟩ := (read x (alg.trans D dh x d) r rh).mp edge
    rwa [z,rx] at mem
  · have xh := alg.trans D dh x (xd x xx)
    obtain_dep ⟨z,zh,zx⟩ := c.onto x (c.sub x xh)
    exact (sat x).mpr ((table x (dw x (xd x xx)) r rw).mpr
      ((read x xh r rh).mpr ⟨z,zh,zx,by rw [zx,rx]; exact xx⟩))

end

include Z

theoremₛ dj_patch_recover_l (hw : M.IsOmega ω)
    (host : Dj_host_d κ H) (alg : Rj_algebra_d κ H Good)
    (rh : M.mem R H) (step : Ja_step_d R H Y) (dh : M.mem D H)
    (joint : ∀ r, M.mem r H → ∃ W, M.mem W Ω ∧ M.MemberSubset D W ∧ M.mem r W)
    (xy : M.mem X Y) (xd : M.MemberSubset X D) : M.mem X H := by
  have see {L} (c : Rj_chart_m H Good L) :
      Rj_rel_d H Good (fun x _ => M.mem (c.π x) R) := by
    refine (c.old.comp_l alg ((alg.id_l Z).mem_l alg (alg.const_l Z rh))).congr_l ?_
    intro x _ _ _
    exact ⟨fun ⟨_,_,eq,yr⟩ => eq.symm ▸ yr,fun xr => ⟨_,alg.trans R rh _ xr,rfl,xr⟩⟩
  obtain_dep ⟨B,cb,xb⟩ := alg.successor_l Z hw see (by
    intro F
    obtainₛ V,sep := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) → ∃ J,
      (Formula.satisfies_isTransitive_iff(J) ∧ H ⊆ J ∧ ∃ P Q,
        Dj_patch_d(H,Y,Ω,P) ∧ Dj_patch_d(H,Y,Ω,Q) ∧ Rj_table_d(H,J,P,Q)) ∧ S ∈ J⟫
    exact ⟨V,sep⟩) step xy
  obtain ⟨c⟩ := cb.chart_l
  exact c.patch_recover_l Z host alg dh joint xb xd

theoremₛ dj_patch_obstruction_l (hw : M.IsOmega ω)
    {a} (oa : M.IsOrdinal a) (lev : Ja_value_d R a H) (kh : M.mem κ H)
    (ne : ∃ i, M.mem i κ) (rh : M.mem R H)
    (step : Ja_step_d R H Y) (dh : M.mem D H) (sub : M.MemberSubset Ω H)
    (joint : ∀ r, M.mem r H → ∃ W, M.mem W Ω ∧ M.MemberSubset D W ∧ M.mem r W)
    (xy : M.mem X Y) (xd : M.MemberSubset X D) (new : ¬ M.mem X H) :
    ∃ P Q W, Good P ∧ Good Q ∧ M.mem W Ω ∧
      ¬ ∃ T, M.mem T H ∧ Dj_on_d W T (Dj_middle_d H P Q) := by
  have host : Dj_host_d κ H := ⟨kh,R,a,oa,lev⟩
  have target : Dj_host_d H Y := by
    obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
    obtain_dep ⟨J,lj⟩ := ja_value_exists_l K R b
    have eq := ja_step_unique_l K step (ja_successor_l K oa ab lev lj)
    exact ⟨(ja_step_spec_l K step).2.2,R,b,ob,eq.symm ▸ lj⟩
  apply Classical.byContradiction
  intro no
  have alg := dj_patch_algebra_l Z host target sub ne (fun P Q gp gq W wΩ =>
    Classical.byContradiction fun fail => no ⟨P,Q,W,gp,gq,wΩ,fail⟩)
  exact new (dj_patch_recover_l Z hw host alg rh step dh joint xy xd)

end YesMetaZFC.SetTheory.InnerModel
