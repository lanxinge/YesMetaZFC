import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCritical
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureUltrafilter

/-! # 一步超幂保存正规性

回归函数在原测度上为常值时，将大集扩大为该值的全纤维。
同一个内部纤维族容纳传递界中全部函数的见证，因而回归断言可以有界传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Dj_local_normal_d / dj_local_normal_m (D B P Q) in M :=
  ⟪∀ A ∈ P, ∀ f ∈ B, Fn0_d(D, B, f) →
    (∀ i ∈ A, ∀ y ∈ B, rd_entry0_sat_l(i, y, f) → y ∈ i) →
    ∃ y ∈ D, ∃ E ∈ Q, ∀ i ∈ E, rd_entry0_sat_l(i, y, f)⟫

theorem dj_local_normal_delta_l {n} (D B P Q : Term n) : (dj_local_normal_m D B P Q).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (fn0_delta_l ..)
    (.imp (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _))))
      (.existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..)))))))

theorem dj_local_normal_l (k : M.Models KP) {X D U B L P Q : M.Domain}
    (tx : M.TransitiveSet X) (tb : M.TransitiveSet B) (hB : M.mem B X) (hDB : M.mem D B) (hL : M.mem L X)
    (hU : Sf_ultra_d X D U) (hn : Dj_press_down_d X D U)
    (fib : ∀ E, M.mem E L ↔ ∃ f y, M.mem f B ∧ M.mem y B ∧ Rd_fiber_d f y E)
    (hp : Ra_cut_d U B P) (hq : Ra_cut_d U L Q) : Dj_local_normal_d D B P Q := by
  intro A ha f hf fn reg
  obtain_dep ⟨y, E, hy, hE, val⟩ := hn A f (hp.1 A ha).2 (tx B hB f hf) (fn.mono_target_l (tx B hB))
    (fun i v hi hv => reg i hi v (fn.bound_l hv).2 hv)
  obtain_dep ⟨V, v⟩ := rd_fiber_exists_l k f y
  have hV := (fib V).mpr ⟨f, y, hf, tb D hDB y hy, v⟩
  have big := hU.upward E V hE (tx L hL V hV) (fun i hi => (fn.bound_l ((v i).mp hi)).1)
    (fun i hi => (v i).mpr (val i hi))
  exact ⟨y, hy, V, hq.2 V hV big, fun i hi => (v i).mp hi⟩

/-- 目标正规性只施加于目标层已有的函数，并为每个回归函数给出实际的大纤维。 -/
theorem dj_real_normal_l (Z : M.Models ZF) {U a X D R c G p C T Y F V d : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (hd : Dj_real_const_d D p F D d)
    (hn : Dj_press_down_d X D U) : Dj_press_down_d Y d V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := ja_value_closed_l K oa hX
  intro A f hA hf fn reg
  let ξ : Fin 2 → M.Domain := Fin.cases A (fun _ => f)
  obtain_dep ⟨B, W, hB, tb, hDB, _, tw, b, inside⟩ := dj_real_cofinal_l Z oa hX hD hU hG h hr hF ξ
    (Fin.cases ((pred A).mp hA).1 (fun _ => hf))
  obtain_dep ⟨L, hL, fib⟩ := rt_fibers_l k cl.1 hB tb
  obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k U B
  obtain_dep ⟨Q, hq⟩ := ra_cut_exists_l k U L
  have hP := cl.2 B hB P hp
  have hQ := cl.2 L hL Q hq
  obtain_dep ⟨P₁, _, p'⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hP
  obtain_dep ⟨Q₁, _, q'⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hQ
  let ρ : Env M 4 := ⟨Fin.cases D (Fin.cases B (Fin.cases P (fun _ => Q))), fun _ => D⟩
  let η : Env M 4 := ⟨Fin.cases d (Fin.cases W (Fin.cases P₁ (fun _ => Q₁))), fun _ => d⟩
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF
    (dj_local_normal_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (dj_local_normal_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ η
    (Fin.cases hD (Fin.cases hB (Fin.cases hP (fun _ => hQ))))
    (Fin.cases hd (Fin.cases b (Fin.cases p' (fun _ => q'))))
  have src := dj_local_normal_l k (ja_value_trans_l K hX) tb hB hDB hL hU hn fib hp hq
  have tar : Dj_local_normal_d d W P₁ Q₁ := (dj_local_normal_sat_l Z.1 η _ _ _ _).mp
    (tr.mp ((dj_local_normal_sat_l Z.1 ρ _ _ _ _).mpr src))
  have A₁ := (dj_real_trace_l Z oa hX hD hU hG h hr hF pred b p' hp (inside 0)).mp hA
  have range i y (hy : Rd_entry_d i y f) := (rd_entry_transitive_l tw (inside 1) hy).2
  have fn' : Fn0_d d W f := by
    refine ⟨?_, ?_, fun i hi y hy v hv iy iv => fn.2.2 i hi y (fn.bound_l iy).2 v (fn.bound_l iv).2 iy iv⟩
    · intro p hp
      obtain_dep ⟨i, hi, y, _, he⟩ := fn.1 p hp
      exact ⟨i, hi, y, range i y ⟨p, he, hp⟩, he⟩
    · intro i hi
      obtain_dep ⟨y, _, iy⟩ := fn.2.1 i hi
      exact ⟨y, range i y iy, iy⟩
  obtain_dep ⟨y, hy, E, hE, val⟩ := tar A A₁ f (inside 1) fn' (fun i hi v _ iv => reg i v hi iv)
  exact ⟨y, E, hy, dj_real_mark_sup_l Z oa hX hD hU hG h hr hF pred q' (fun x hx => (hq.1 x hx).2) E hE, val⟩

end YesMetaZFC.SetTheory.InnerModel
