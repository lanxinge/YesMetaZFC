import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 单测度层的内部完备性

只要求容纳值域的测度迹属于本层。若一个短序列的交不是测度一集，在其补集上逐点选择见证该点遗漏的下标。
把定义域限制到下标上界之后便得到回归函数，正规性给出矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

variable (e : Extensional M) in
private set_predicate Dj_miss_d / dj_miss_m (μ U f D i x) in M using e :=
  ⟪x ∈ D → i ∈ μ ∧ ∃ A ∈ U, rd_entry0_sat_l(i,A,f) ∧ x ∉ A⟫

include Z in
theoremₛ Dj_stage_d.complete_l {κ X V U μ f} (st : Dj_stage_d κ X V)
    (ux : M.mem U X) (sub : M.MemberSubset U V) (mk : M.mem μ κ) (fx : M.mem f X) (ff : Fn0_d μ U f) :
    ∃ B, M.mem B X ∧ M.mem B V ∧ ∀ x, M.mem x B ↔ M.mem x κ ∧ Ed_all_d μ U f x := by
  classical
  obtain_dep ⟨a, oa, lx⟩ := st.level
  have tr := ja_value_trans_l K lx
  have mx := tr κ st.index μ mk
  let ρ : Env M 3 := ⟨Fin.cases μ (Fin.cases U (fun _ => f)), fun _ => κ⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ed_all_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ed_all_delta_l .. }
  obtain_dep ⟨B, bx, cut⟩ := ja_separation_l Z oa lx st.index φ ρ (Fin.cases mx (Fin.cases ux (fun _ => fx)))
  have read x : M.mem x B ↔ M.mem x κ ∧ Ed_all_d μ U f x :=
    (cut x).trans (and_congr_right fun _ => readₛ ed_all_sat_l Z.1 ..)
  obtain_dep ⟨D, dx, diff⟩ := (ja_value_closed_l K oa lx).1.exists_l k .diff st.index bx st.index
  have bk : M.MemberSubset B κ := fun x hx => ((read x).mp hx).1
  refine ⟨B, bx, ?_, read⟩
  rcases st.ultra.decides B D bx bk dx diff with ub | ud
  · exact ub
  let η : Env M 4 := ⟨fun i => [μ, U, f, D].get i, fun _ => κ⟩
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ dj_miss_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ .imp (.mem ..) (.conj (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))) }
  have sat i x : ψ.toBinarySchema.denote η i x ↔ Dj_miss_d μ U f D i x := readₛ dj_miss_sat_l Z.1 ..
  have total x (xk : M.mem x κ) : ∃ i, M.mem i κ ∧ ψ.toBinarySchema.denote η i x := by
    by_cases xd : M.mem x D
    · apply Classical.byContradiction
      intro no
      apply ((diff x).mp xd).2
      refine (read x).mpr ⟨xk, ?_⟩
      intro i im A au ia
      exact Classical.byContradiction fun na => no ⟨i, st.ordinal.transitive μ mk i im,
        (sat i x).mpr (fun _ => ⟨im, A, au, ia, na⟩)⟩
    · exact ⟨μ, mk, (sat μ x).mpr (fun h => (xd h).elim)⟩
  obtain_dep ⟨g, gx, fg, wrong⟩ := ja_uniform_l Z oa lx st.index st.index ψ η
    (Fin.cases mx (Fin.cases ux (Fin.cases fx (Fin.cases dx (fun i => i.elim0))))) total
  have miss x i (xi : Rd_entry_d x i g) := (sat i x).mp (wrong x i xi)
  obtain_dep ⟨T, tu, tail⟩ := st.tails μ mk
  obtain_dep ⟨H, hu, hd, ht⟩ := st.ultra.base.meet D T ud tu
  obtain_dep ⟨i, T₀, _, vu, val⟩ := st.normal H g hu gx (fg.mono_target_l (tr κ st.index))
    (fun x y xh xy => (st.ordinal.mem (st.ultra.base.bounds H hu x xh)).transitive μ
      (tail x (ht x xh)) y (miss x y xy (hd x xh)).1)
  obtain_dep ⟨R, ru, rv, rd⟩ := st.ultra.base.meet T₀ D vu ud
  obtain_dep ⟨x, xr⟩ := st.ultra.proper R ru
  obtain_dep ⟨_, A, au, ia, _⟩ := miss x i (val x (rv x xr)) (rd x xr)
  obtain_dep ⟨S, su, sr, sa⟩ := st.ultra.base.meet R A ru (sub A au)
  obtain_dep ⟨y, ys⟩ := st.ultra.proper S su
  obtain_dep ⟨_, E, _, ie, ye⟩ := miss y i (val y (rv y (sr y ys))) (rd y (sr y ys))
  exact (ye ((fn0_function_l k ff).1.2 i A E ia ie ▸ sa y ys)).elim

end YesMetaZFC.SetTheory.InnerModel
