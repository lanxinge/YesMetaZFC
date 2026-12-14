import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderStable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreStationary

/-! # 到达背景正则点的良基长扩张给出可测内模型

对每个 K 矩阵 R 选取稳定点 a。把 R 从 a 搬到总支撑 θ，所得矩阵的
第 θ 列正好记录各行是否含有 club。这一步同时给出弱顺从性和可数交，
不要求 K 的后继在背景中有不可数共尾度。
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
variable (club : Oc_club_d θ H)
  (row : ∀ α, M.mem α H → Dj_closed_support_d k ω κ X θ Y j α)
include club row

omit wt reg club row in
theoremₛ Dj_long_d.link_entry_l {R T}
    (s : Dj_long_d k ω κ X θ Y j α) (t : Dj_long_d k ω κ X θ Y j β)
    (sub : M.MemberSubset α β)
    (xy : Dj_link_d k ω κ j α β x y) (ab : Dj_link_d k ω κ j α β A H)
    (rt : Dj_link_d k ω κ j α β R T) : Rd_entry_d x A R ↔ Rd_entry_d y H T := by
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (i a f : M.Domain) : Env M 3 := ⟨Fin.cases i (Fin.cases a (fun _ => f)),fun _ => i⟩
  have read i a f : Formula.satisfies (ρ i a f) φ ↔ Rd_entry_d i a f := rd_entry0_sat_l Z.1 ..
  have law := s.link_delta_l C hw t sub (φ := φ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ x A R) (ρ y H T) (Fin.cases xy (Fin.cases ab (fun _ => rt)))
  exact (read x A R).symm.trans (law.trans (read y H T))

variable (top : Dj_closed_support_d k ω κ X θ Y j θ)
include top

theoremₛ dj_stable_columns_l {R} (cr : Dj_core_d k ω R) :
    ∃ T, Dj_core_d k ω T ∧ ∀ i, M.mem i θ →
      ∃ D, Oc_club_d θ D ∧ ∀ b, M.mem b D → (Rd_entry_d i b R ↔ Rd_entry_d i θ T) := by
  obtain_dep ⟨a,ah,fix⟩ := dj_stable_set_l C hw wt reg club row cr
  have s := (row a ah).toDj_long_d
  have at' := reg.isCardinal.1.transitive a (club.1.1 a ah)
  obtain_dep ⟨T,rt⟩ := s.link_total_l C hw top.toDj_long_d at' cr
  refine ⟨T,(s.link_ends_l C hw top.toDj_long_d rt).2,fun i it => ?_⟩
  obtain_dep ⟨D,cd,late⟩ := oc_tail_club_l k reg.isLimitOrdinal (club.1.1 a ah)
  obtain_dep ⟨E,ce,large⟩ := oc_tail_club_l k reg.isLimitOrdinal it
  obtain_dep ⟨L,cl,both⟩ := oc_inter_club_l I Z hw wt reg cd ce
  obtain_dep ⟨B,cb,read⟩ := oc_inter_club_l I Z hw wt reg club cl
  refine ⟨B,cb,fun b bb => ?_⟩
  obtain ⟨bh,bl⟩ := (read b).mp bb
  obtain ⟨bd,be⟩ := (both b).mp bl
  have ab := ((late b).mp bd).2
  have ib := ((large b).mp be).2
  have bt := reg.isCardinal.1.transitive b (club.1.1 b bh)
  have r := (row b bh).toDj_long_d
  obtain_dep ⟨U,ru⟩ := r.link_total_l C hw top.toDj_long_d bt cr
  have eq := s.link_unique_l C hw top.toDj_long_d
    (r.link_comp_l C hw (fix b bh ab) top.toDj_long_d bt ru) rt
  subst U
  obtain ⟨move,keep⟩ := (row b bh).critical_l C hw top bt
  exact r.link_entry_l C hw top.toDj_long_d bt (keep i ib) move ru

theoremₛ dj_stable_amen_l {U} (u : Oc_slice_d θ θ U) : Dj_amen_d k ω θ U := by
  rintro T ⟨ct,f,cf,inj⟩
  obtainₛ Q, sq := ⟪θ ×ₖ θ⟫
  obtain_dep ⟨R,cr,_,read⟩ := dj_matrix_l Z hw reg.isCardinal.1 sq ct cf inj
  obtain_dep ⟨S,cs,cols⟩ := dj_stable_columns_l C hw wt reg club row top cr
  refine dj_column_cut_l Z hw reg.isCardinal.1 ct cf cs (fn0_of_function_l k inj.1)
    (fun x xu => ((u x).mp xu).1) (fun x i xi xt => ?_)
  obtain_dep ⟨D,cd,test⟩ := cols i (inj.1.output_mem_of_pairMember xi)
  have same b (bd : M.mem b D) := (read x i xi b (cd.1.1 b bd)).trans (test b bd)
  constructor
  · intro xu
    obtain_dep ⟨_,E,ce,all⟩ := (u x).mp xu
    obtain_dep ⟨B,cb,both⟩ := oc_inter_club_l I Z hw wt reg cd ce
    obtain_dep ⟨b,bb,_⟩ := cb.2 ω wt
    obtain ⟨bd,be⟩ := (both b).mp bb
    exact (same b bd).mp (all b (cb.1.1 b bb) be)
  · exact fun h => (u x).mpr ⟨xt,D,cd,fun b _ bd => (same b bd).mpr h⟩

omit club row top in
/-- 只有原片段需要小。并不要求给出 K 的某个自嵌入作为参数。 -/
theoremₛ Dj_region_map_d.measurable_l (r : Dj_region_map_d k ω κ X θ Y j)
    (mt : M.mem μ θ) (size : M.CardinalLessOrEqual I X μ) (wf : Dj_long_wf_d k ω κ j θ) :
    Im_measurable_d Z := by
  obtain_dep ⟨top,H,club,row⟩ := r.club_l C hw wt reg mt size wf
  obtain_dep ⟨U,u⟩ := oc_slice_exists_l Z θ θ
  have amen := dj_stable_amen_l C hw wt reg club row top u
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨B,cb,_,split⟩ := dj_slice_split_l C hw wt reg (oc_stationary_self_l reg.isLimitOrdinal) u no amen
  obtain_dep ⟨D,cd,constant⟩ := dj_stable_club_l C hw wt reg club row cb
  obtain ⟨⟨x,_,xd,xb⟩,y,_,yd,yb⟩ := split D cd
  exact constant.elim (fun yes => yb (yes y yd)) (fun neg => neg x xd xb)

end YesMetaZFC.SetTheory.InnerModel
