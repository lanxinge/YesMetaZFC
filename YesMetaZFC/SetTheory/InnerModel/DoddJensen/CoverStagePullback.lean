import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTightMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseReflect
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates

/-! # 共同可迭代层的原像和有界码

将共同层的谓词先限制到其载体，不改变载体和可迭代性。将这一对放入
同一张逆坍塌图的像中后，原像给出 K 内以 κ 为测度序数的可迭代层。
在 κ 以下它与原像秩段看见的有界码完全相同；在 κ 本身只断言一个方向。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U Y V : M.Domain} {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_local_stage_d.trace_l (s : Dj_local_stage_d k ω δ Y U) :
    ∃ V, Ra_cut_d U Y V ∧ M.MemberSubset V Y ∧ Dj_local_stage_d k ω δ Y V := by
  obtain_dep ⟨T,cut⟩ := ra_cut_exists_l k U Y
  have st := s.2.2.1.stage_l Z
  obtain_dep ⟨a,oa,lev⟩ := st.level
  refine ⟨T,cut,fun x h => (cut.1 x h).1,s.1,Dj_core_d.cut_l Z hw s.2.1 s.1 cut,?_,s.2.2.2⟩
  exact s.2.2.1.initial_l Z ⟨a,a,oa,oa,fun _ p => p,lev,lev,cut⟩ st.index

variable (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include g

theoremₛ Dj_hull_map_d.upper_pull_l {u v} (uv₀ : Rd_entry_d u v j)
    (read : (⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ :
      Lr_formula) ∈ Φ)
    (cy : Dj_core_d k ω Y) (cv : Dj_core_d k ω V)
    (it : Dj_iterable_d k v Y V) (sub : M.MemberSubset V Y)
    (xy : Rd_entry_d X Y j) (uv : Rd_entry_d U V j) :
    Dj_core_d k ω X ∧ Dj_core_d k ω U ∧ M.MemberSubset U X ∧ Dj_iterable_d k u X U := by
  have m := g.toLr_map_d
  have ux : M.MemberSubset U X := by
    intro t tu
    obtain_dep ⟨z,tz⟩ := m.value_l (m.trans U (m.src_l uv) t tu)
    exact (m.mem_l Z hw tz xy).mpr (sub z ((m.mem_l Z hw tz uv).mp tu))
  refine ⟨g.pull X Y xy cy,g.pull U V uv cv,ux,
    dj_lr_iterable_l Z hw m ?_ ux it sub uv₀ xy uv⟩
  let N := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let d : N.Domain := ⟨u,m.src_l uv₀⟩
  let x : N.Domain := ⟨X,m.src_l xy⟩
  let u : N.Domain := ⟨U,m.src_l uv⟩
  let ρ : Env N 3 := ⟨Fin.cases d (Fin.cases x (fun _ => u)),fun _ => d⟩
  let σ : Env M 3 := ⟨Fin.cases v (Fin.cases Y (fun _ => V)),fun _ => v⟩
  have eq := m.sat_l Z hw read ρ σ (Fin.cases uv₀ (Fin.cases xy (fun _ => uv)))
  have r : Dj_stage_d d x u := (dj_stage_read_l l ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_stage_read_l k σ .newest (.bound 1) (.bound 2)).mpr (it.stage_l Z)))
  obtain_dep ⟨a,oa,lev⟩ := r.level
  exact (dj_stage_image_iff_l l k Subtype.val (fun _ _ h => Subtype.ext h)
    (rt_model_full_l m.trans m.ne_l) oa lev).mp r

theoremₛ Dj_hull_map_d.stage_pull_l
    (read : (⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ :
      Lr_formula) ∈ Φ)
    (s : Dj_local_stage_d k ω δ Y V) (sub : M.MemberSubset V Y)
    (xy : Rd_entry_d X Y j) (uv : Rd_entry_d U V j) :
    Dj_core_d k ω X ∧ Dj_core_d k ω U ∧ M.MemberSubset U X ∧ Dj_iterable_d k κ X U :=
  g.upper_pull_l Z hw g.move read s.1 s.2.1 s.2.2.1 sub xy uv

end

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
include hw g

theoremₛ Dj_lift_d.stage_code_l {x Q b}
    (s : Dj_local_stage_d k ω δ Y V) (xy : Rd_entry_d X Y j)
    (be : M.mem b η) (sq : M.IsCartesianProduct I Q b b)
    (loc : M.MemberSubset x b ∨ M.MemberSubset x Q) (xx : M.mem x X) : M.mem x A := by
  have m := g.toLr_map_d
  obtain_dep ⟨z,xz⟩ := m.value_l (m.trans X (m.src_l xy) x xx)
  exact g.low_code_l Z hw be sq loc xz (s.1.transitive_l Z ((m.mem_l Z hw xz xy).mp xx))

theoremₛ Dj_lift_d.stage_code_iff_l {x Q b}
    (hd : M.IsHartogsNumber I δ μ) (wm : M.mem ω μ)
    (s : Dj_local_stage_d k ω δ Y V) (xy : Rd_entry_d X Y j)
    (bk : M.mem b κ) (sq : M.IsCartesianProduct I Q b b)
    (loc : M.MemberSubset x b ∨ M.MemberSubset x Q) : M.mem x X ↔ M.mem x A := by
  refine ⟨g.stage_code_l C hw s xy (g.height.transitive κ g.above b bk) sq loc,fun xa => ?_⟩
  have m := g.toLr_map_d
  obtain_dep ⟨z,xz⟩ := m.value_l (g.subLevel x xa)
  let φ := ra_bounded_m (.newest : Term 2) (.bound 1)
  let ρ (u : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => u),fun _ => b⟩
  have sat u : Formula.satisfies (ρ u) φ ↔ Ra_bounded_d b u := ra_bounded_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
    (ρ x) (ρ z) (Fin.cases (g.fixed b bk) (fun _ => xz))
  have low := (ra_bounded_iff_l sq).mp ((sat z).mp
    (eq.mp ((sat x).mpr ((ra_bounded_iff_l sq).mpr loc))))
  have im := dj_core_inner_l Z ω
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  let i : D.Domain := ⟨b,dj_core_ordinal_l Z b (g.limit.1.mem bk)⟩
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have bd : D.mem i d := hd.1.transitive κ g.upper b bk
  have wd := hd.1.transitive κ g.upper ω (g.limit.1.transitive μ g.lower ω wm)
  exact (m.mem_l Z hw xz xy).mpr
    (s.2.2.2 z (dj_bounded_hered_l C hw wd cd bd sq (g.target x z xa xz) low))

end

end YesMetaZFC.SetTheory.InnerModel
