import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMeasure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable

/-! # 由逆坍塌直接验证第一超幂的良基性

不要求整个前鼠模型是小壳的元素。只要每个代表函数都在壳内，
映到目标以后在种子上求值，商上的下降就成为真实的成员下降。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ B j U X V R c G p A T : M.Domain} {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_value_set_d / dj_value_set_m (κ j G p D x) in M :=
  ⟪∃ v ∈ D, ∃ f ∈ G, ∃ F, rd_entry0_sat_l(f,v,p) ∧ rd_entry0_sat_l(f,F,j) ∧ rd_entry0_sat_l(κ,x,F)⟫

set_predicate Dj_pointwise_d / dj_pointwise_m (P D E f g) in M :=
  ⟪∀ i ∈ P, ∃ x ∈ D, ∃ y ∈ E, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

theoremₛ dj_pointwise_delta_l {n} (P D E f g : Term n) : (dj_pointwise_m P D E f g).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))

theoremₛ dj_pointwise_image_l {P P' D D' E E' f g F H} (hw : M.IsOmega ω)
    (h : Lr_map_d k ω B j Φ) (pp : Rd_entry_d P P' j) (dd : Rd_entry_d D D' j)
    (ee : Rd_entry_d E E' j) (ff : Rd_entry_d f F j) (gh : Rd_entry_d g H j) :
    Dj_pointwise_d P D E f g ↔ Dj_pointwise_d P' D' E' F H := by
  let φ := dj_pointwise_m (.newest : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let ρ (u v w a b : M.Domain) : Env M 5 := ⟨fun i => [u,v,w,a,b].get i, fun _ => u⟩
  have sat u v w a b : Formula.satisfies (ρ u v w a b) φ ↔ Dj_pointwise_d u v w a b := dj_pointwise_sat_l Z.1 ..
  have eq := h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (dj_pointwise_delta_l ..)
    (ρ P D E f g) (ρ P' D' E' F H)
    (Fin.cases pp (Fin.cases dd (Fin.cases ee (Fin.cases ff (Fin.cases gh (fun i => i.elim0))))))
  exact (sat P D E f g).symm.trans (eq.trans (sat P' D' E' F H))

namespace Dj_raw_d
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ) (kd : Rd_entry_d κ δ j)
  (lt : M.mem κ δ) (u : Ed_filter_d I j κ κ U)
  (st : Dj_stage_d κ X V) (sub : M.MemberSubset X B)
  (vu : M.MemberSubset V U) (raw : Dj_raw_d κ X V R c G p A T)
include hw h kd lt u st sub vu raw

omit lt u vu in
private theoremₛ function_l .. (fg : M.mem f G) (ff) :
    ∃ D D', Rd_entry_d D D' j ∧ Fn0_d κ D f ∧ Fn0_d δ D' F := by
  obtain_dep ⟨_, oa, ly⟩ := st.level
  obtain ⟨fx, fn⟩ := (raw.2.2.1 f).mp fg
  obtain_dep ⟨D, dx, ran⟩ := (ja_value_closed_l K oa ly).1.exists_l k .range fx fx fx
  obtain_dep ⟨D', dd⟩ := h.value_l (sub D dx)
  have fd := fn.retarget_l (C := D) (fun i y iy => (ran y).mpr ⟨i, iy⟩)
  obtain_dep ⟨_, _, _, _, _, tr, src, dst, map, _⟩ := h.graph
  exact ⟨D, D', dd, fd, (map.function_l Z hw h.trans tr src dst kd dd ff).mp fd⟩

omit lt in
private theoremₛ evaluation_l {f g F H x y a b}
    (fa : Rd_entry_d f a p) (gb : Rd_entry_d g b p) (ab : Rd_entry_d a b T)
    (ff gh) (fx : Rd_entry_d κ x F) (hy : Rd_entry_d κ y H) :
    M.mem x y := by
  have model := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨D, D', dd, fd, fd'⟩ := raw.function_l Z hw h kd st sub (model.map.projection.input_mem_of_pairMember fa) ff
  obtain_dep ⟨E, E', ee, ge, ge'⟩ := raw.function_l Z hw h kd st sub (model.map.projection.input_mem_of_pairMember gb) gh
  obtain_dep ⟨P, pv, big⟩ := (model.relation f g a b fa gb).mp ab
  obtain_dep ⟨_, P', pp, kp⟩ := (u P).mp (vu P pv)
  have before : Dj_pointwise_d P D E f g := by
    intro i ip
    obtain_dep ⟨r, _, s, _, ir, is', rs⟩ := big i ip
    exact ⟨r, (fd.bound_l ir).2, s, (ge.bound_l is').2, ir, is', ((raw.2.1 r s).mp rs).2.2⟩
  obtain_dep ⟨r, _, s, _, kr, ks, rs⟩ :=
    (dj_pointwise_image_l Z hw h pp dd ee ff gh).mp before κ kp
  exact (fn0_function_l k fd').1.2 κ r x kr fx ▸ (fn0_function_l k ge').1.2 κ s y ks hy ▸ rs

theoremₛ seed_wf_l : Wf_rel_d A T := by
  have model := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨_, _, _, L, _, tr, _, _, map, _⟩ := h.graph
  intro D da ne
  obtainₛ E, read := ⟪x ∈ L | Dj_value_set_d(κ, j, G, p, D, x)⟫
  have realize a (ad : M.mem a D) : ∃ f F x, Rd_entry_d f a p ∧ Rd_entry_d f F j ∧
      Rd_entry_d κ x F ∧ M.mem x E := by
    obtain_dep ⟨f, fa⟩ := (model.map.range a).mp (da a ad)
    have fg := model.map.projection.input_mem_of_pairMember fa
    obtain_dep ⟨F, ff⟩ := h.value_l (sub f ((raw.2.2.1 f).mp fg).1)
    obtain_dep ⟨_, _, _, _, fn⟩ := raw.function_l Z hw h kd st sub fg ff
    obtain_dep ⟨x, _, fx⟩ := fn.2.1 κ lt
    have xl := (rd_entry_transitive_l tr (map.1.1.output_mem_of_pairMember ff) fx).2
    exact ⟨f, F, x, fa, ff, fx, (read x).mpr ⟨xl, a, ad, f, fg, F, fa, ff, fx⟩⟩
  obtain_dep ⟨a, ad⟩ := ne
  obtain_dep ⟨_, _, x, _, _, _, xe⟩ := realize a ad
  obtain_dep ⟨y, ye, least⟩ := KP.mem_minimal_exists_d k ⟨x, xe⟩
  obtain_dep ⟨_, b, bd, g, _, H, gb, gh, hy⟩ := (read y).mp ye
  refine ⟨b, bd, fun v vd vb => ?_⟩
  obtain_dep ⟨f, F, z, fv, ff, fz, ze⟩ := realize v vd
  exact least z ze (raw.evaluation_l Z hw h kd u st sub vu fv gb vb ff gh fz hy)

end Dj_raw_d

theoremₛ Dj_stage_d.seed_successor_l (hw h)
    (kd : Rd_entry_d κ δ j) (lt : M.mem κ δ) (u : Ed_filter_d I j κ κ U)
    (st : Dj_stage_d κ X V) (sub : M.MemberSubset X B) (vu : M.MemberSubset V U) :
    ∃ d Y W g, Dj_succ_d κ X V d Y W g := by
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨_, _, _, _, _, _, raw⟩ := dj_ultrapower_l Z oa lx st.index st.ultra.base
  have wf := raw.seed_wf_l Z hw h kd lt u st sub vu
  obtain_dep ⟨_, _, _, _, next, _⟩ := dj_succ_of_wf_l Z st raw wf
  exact ⟨_, _, _, _, next⟩

end YesMetaZFC.SetTheory.InnerModel
