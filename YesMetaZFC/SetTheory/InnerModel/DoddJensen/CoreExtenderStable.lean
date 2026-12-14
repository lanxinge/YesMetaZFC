import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPress

/-! # 固定序数的稳定性与 K 子集的最终齐性

选取共同早期支撑上最小的原像。对再晚的支撑，先越过它走到另一个
命中该序数的点。过渡不降低序数，最小性又给出反向界。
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

/-- 在某一步之后，每个从该步出发的过渡都固定指定序数。 -/
theoremₛ dj_stable_ordinal_l (ox : M.IsOrdinal x) :
    ∃ a, M.mem a H ∧ ∀ b, M.mem b H → M.mem a b → Dj_link_d k ω κ j a b x x := by
  obtain_dep ⟨γ,S,a,r,gh,st,ha,rx,hit⟩ := dj_min_inverse_l C hw wt reg club row ox
  obtain_dep ⟨ah,_,_⟩ := hit a ha
  refine ⟨a,ah,fun b bh ab => ?_⟩
  obtain_dep ⟨D,cd,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal (club.1.1 b bh)
  obtain_dep ⟨c,cs,dc⟩ := st.2 D cd
  have bc := ((tail c).mp dc).2
  obtain_dep ⟨ch,_,w,wx,rw⟩ := hit c cs
  have pa := (row a ah).toDj_long_d
  have pb := (row b bh).toDj_long_d
  have pc := (row c ch).toDj_long_d
  have pg := (row γ gh).toDj_long_d
  have ab' := (row b bh).ordinal.transitive a ab
  have bc' := (row c ch).ordinal.transitive b bc
  obtain_dep ⟨y,xy⟩ := pa.link_total_l C hw pb ab' (dj_core_ordinal_l Z x ox)
  obtain_dep ⟨z,yz⟩ := pb.link_total_l C hw pc bc' (pa.link_ends_l C hw pb xy).2
  have ry := pa.link_comp_l C hw rx pb ab' xy
  have rz := pb.link_comp_l C hw ry pc bc' yz
  have zx : M.MemberSubset z x := by
    rcases rw with eq | lt
    · exact pg.link_unique_l C hw pc (eq ▸ rz) wx ▸ fun _ h => h
    · exact ox.transitive z ((pg.link_mem_l C hw pc rz wx).mp lt)
  have le := pa.link_above_l C hw pb ab' xy ox
  have up := pb.link_above_l C hw pc bc' yz ((pa.link_ord_l C hw pb ab' xy).mp ox)
  have eq := Z.1.eq_of_same_members y x (fun v => ⟨fun vy => zx v (up v vy),le v⟩)
  exact eq ▸ xy

theoremₛ dj_stable_set_l (cx : Dj_core_d k ω x) :
    ∃ a, M.mem a H ∧ ∀ b, M.mem b H → M.mem a b → Dj_link_d k ω κ j a b x x := by
  let u : D.Domain := ⟨x,cx⟩
  obtain_dep ⟨q,code⟩ := dj_core_code_l C hw u
  have im := dj_core_inner_l Z ω
  have oq := (KP.kp_ord_image_l l k e im.inj im.full).mp (od_eval_ordinal_l J W code)
  obtain_dep ⟨a,ah,fix⟩ := dj_stable_ordinal_l C hw wt reg club row oq
  exact ⟨a,ah,fun b bh ab => (row a ah).link_code_l C hw (row b bh).toDj_long_d
    ((row b bh).ordinal.transitive a ab) code (fix b bh ab)⟩

/-- 因为过渡把临界点送到下一个支撑，每个 K 集合在这条 club 上最终常值。 -/
theoremₛ dj_stable_club_l .. (cx) :
    ∃ D, Oc_club_d θ D ∧ ((∀ b, M.mem b D → M.mem b x) ∨ ∀ b, M.mem b D → ¬ M.mem b x) := by
  obtain_dep ⟨a,ah,fix⟩ := dj_stable_set_l C hw wt reg club row cx
  obtain_dep ⟨E,ce,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal (club.1.1 a ah)
  obtain_dep ⟨D,cd,both⟩ := oc_inter_club_l I Z hw wt reg club ce
  have same b (bd : M.mem b D) : M.mem a x ↔ M.mem b x := by
    obtain ⟨bh,be⟩ := (both b).mp bd
    have ab := ((tail b).mp be).2
    have move := ((row a ah).critical_l C hw (row b bh) ((row b bh).ordinal.transitive a ab)).1
    exact (row a ah).link_mem_l C hw (row b bh).toDj_long_d move (fix b bh ab)
  exact ⟨D,cd,(Classical.em (M.mem a x)).imp (fun ax b h => (same b h).mp ax)
    (fun ax b h bx => ax ((same b h).mpr bx))⟩

end YesMetaZFC.SetTheory.InnerModel
