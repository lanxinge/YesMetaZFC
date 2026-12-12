import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseConstruct
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRelative

/-! # 鼠模型顺序给出相对构造类的嵌套

先在较大鼠模型的相对模型内重建比较所用的迭代，再把较小鼠模型拉回。
因此比较关系直接给出原鼠模型的构造关系，及其生成的整个相对类的包含。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem Dj_mouse_lt_d.construct_l (Z : M.Models ZF) {ω s t : M.Domain} (hw : M.IsOmega ω)
    (h : Dj_mouse_lt_d (ZF.modelsKP Z) ω s t) : Dj_mouse_construct_d t s := by
  let k := ZF.modelsKP Z
  let K₀ := ZF.models_kpi_l Z
  obtain_dep ⟨κ, E, Y, U, C, W, v, ty, iterate, cv, recovered⟩ := h.construct_from_iterate_l Z hw
  have m : Dj_mouse1_d k ω E Y U := by
    obtain_dep ⟨_, _, _, _, _, _, tm, _⟩ := h
    obtain_dep ⟨D, X, V, tx, mouse, _⟩ := tm
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l ty tx
    exact mouse
  obtain_dep ⟨S, hS⟩ := ZF.tc_exists_l (kp_pair_l k) Z t
  obtain ⟨hE, hY, hU⟩ := rd_triple_mem_l ty hS.1 hS.2.1
  have known {x : M.Domain} (hx : M.mem x S) := Relative.la_transitive_l S K₀ hS.1 (Relative.la_seed_l S K₀) hx
  obtain ⟨cκ, cC, cW⟩ := Relative.la_measure_iterate_l Z hS.1 (known hE) (known hY) (known hU)
    (dj_stage0_iff_l.mp m.1) m.2.1 iterate
  have cV := Relative.la_closed_l S K₀ .triple cκ cC cW (rd_triple_value_l Z.1 cv)
  exact Dj_mouse_construct_d.mono_l Z ⟨S, hS, cV⟩ recovered

theorem Dj_mouse_lt_d.nesting_l (Z : M.Models ZF) {ω s t x : M.Domain} (hw : M.IsOmega ω)
    (h : Dj_mouse_lt_d (ZF.modelsKP Z) ω s t) (hx : Dj_mouse_construct_d s x) : Dj_mouse_construct_d t x :=
  Dj_mouse_construct_d.mono_l Z (h.construct_l Z hw) hx

theorem dj_mouse_compare_l (Z : M.Models ZFC) {ω s t : M.Domain} (hw : M.IsOmega ω)
    (hs : Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω s)
    (ht : Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω t) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    s = t ∨ Dj_mouse_lt_d k ω s t ∨ Dj_mouse_lt_d k ω t s := by
  let Z₀ := ZFC.models_zf_l Z
  obtain_dep ⟨B, hB⟩ := KP.exists_pair (ZF.modelsKP Z₀) s t
  have mice x (hx : M.mem x B) := ((hB x).mp hx).elim (fun eq => eq.symm ▸ hs) (fun eq => eq.symm ▸ ht)
  obtain_dep ⟨R, order, read⟩ := dj_mouse_wellorder_l Z hw mice
  exact (order.linear.2.2 s ((hB s).mpr (.inl rfl)) t ((hB t).mpr (.inr rfl))).imp
    (Z₀.1.eq_of_same_members s t) (fun h => h.imp (fun h => ((read s t).mp h).2.2) (fun h => ((read t s).mp h).2.2))

/-- 任意有限个元素可以同放入一个真实鼠模型生成的相对模型。 -/
theorem dj_constructible_common_l (Z : M.Models ZFC) {ω : M.Domain} (hw : M.IsOmega ω)
    (mouse : ∃ s, Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω s)
    {n : Nat} (f : Fin n → M.Domain) (hf : ∀ i, Dj_constructible_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω (f i)) :
    ∃ t, Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω t ∧ ∀ i, Dj_mouse_construct_d t (f i) := by
  let Z₀ := ZFC.models_zf_l Z
  induction n with
  | zero => exact mouse.imp (fun _ h => ⟨h, fun i => i.elim0⟩)
  | succ n ih =>
    obtain_dep ⟨t, ht, bound⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    rcases hf 0 with l | ⟨s, hs, h⟩
    · exact ⟨t, ht, Fin.cases (dj_mouse_construct_of_l_l Z₀ l) bound⟩
    · rcases dj_mouse_compare_l Z hw hs ht with eq | st | ts
      · exact ⟨t, ht, Fin.cases (eq ▸ h) bound⟩
      · exact ⟨t, ht, Fin.cases (st.nesting_l Z₀ hw h) bound⟩
      · exact ⟨s, hs, Fin.cases h (fun i => ts.nesting_l Z₀ hw (bound i))⟩

end YesMetaZFC.SetTheory.InnerModel
