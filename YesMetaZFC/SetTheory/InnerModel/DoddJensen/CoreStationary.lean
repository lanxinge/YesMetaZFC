import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverExclusion
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! # 在 K 的小族上有迹的平稳集可以在 K 中分裂
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω δ S U P e : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
open Ideal
variable (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ) (stat : Oc_stationary_d δ S)
  (u : Oc_slice_d δ S U)
include hw wd reg stat u

/-- 若 K 不能分裂 S，限制滤子就在全部 K 关系上正规。 -/
theoremₛ dj_slice_normal_l {B} (inner : ∀ x, M.mem x B → Dj_core_d k ω x)
    (no : ∀ A, Dj_core_d k ω A → ¬ Oc_splits_d δ S A) : Dj_normal_d δ B U := by
  refine ⟨reg.isCardinal.1,u.source_l C hw wd reg stat (fun _ h => no _ (inner _ h)),?_,?_⟩
  · intro i id
    obtain_dep ⟨A,ca,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal id
    exact ⟨A,(u A).mpr ⟨ca.1.1,A,ca,fun _ _ h => h⟩,fun y ya => ((tail y).mp ya).2⟩
  intro A f au fb down
  obtain_dep ⟨y,T,yd,st,ts,row⟩ := u.press_l C hw wd reg stat au down
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => f),fun _ => y⟩
  have read i : φ.toUnarySchema.denote ρ i ↔ Rd_entry_d i y f := readₛ rd_entry0_sat_l Z.1 ..
  have cd := dj_core_ordinal_l Z (ω := ω) δ reg.isCardinal.1
  obtain_dep ⟨W,cw,sep⟩ := cd.sep_l Z hw φ ρ (Fin.cases (cd.transitive_l Z yd) (fun _ => inner f fb))
  have wu := (u.decide_l (A := W) (fun i iw => ((sep i).mp iw).1) (no W cw)).resolve_right (by
    rintro ⟨D,cl,disj⟩
    obtain_dep ⟨i,it,id⟩ := st.2 D cl
    exact disj i (ts i it) id ((sep i).mpr ⟨st.1 i it,(read i).mpr (row i it)⟩))
  exact ⟨y,W,yd,wu,fun i iw => (read i).mp ((sep i).mp iw).2⟩

theoremₛ dj_slice_split_l (no : ¬ Im_measurable_d Z) (amen : Dj_amen_d k ω δ U) :
    ∃ A, Dj_core_d k ω A ∧ Oc_splits_d δ S A := by
  apply Classical.byContradiction
  intro none
  obtainₛ Q, sq := ⟪δ ×ₖ δ⟫
  obtainₛ R, un := ⟪δ ∪ Q⟫
  obtainₛ B, read := ⟪x ∈ 𝒫(R) | Dj_core_d(ω,x)⟫
  have normal := dj_slice_normal_l C hw wd reg stat u (B := B) (fun x xb => ((read x).mp xb).2)
    (fun x cx split => none ⟨x,cx,split⟩)
  have cc : Dj_cc_d ω δ U := by
    intro f fn
    obtain_dep ⟨x,xs,all⟩ := u.meet_l C hw wd reg stat wd fn
    exact ⟨x,stat.1 x xs,all⟩
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ reg.isCardinal.1⟩
  have im := dj_core_inner_l Z ω
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) reg.isCardinal
  apply no
  refine normal.measurable_l C hw wd card sq ?_ amen cc (fun _ h _ => h)
  intro x cx low
  exact (read x).mpr ⟨fun i ix => (un i).mpr (low.imp (fun h => h i ix) (fun h => h i ix)),cx⟩

end YesMetaZFC.SetTheory.InnerModel
