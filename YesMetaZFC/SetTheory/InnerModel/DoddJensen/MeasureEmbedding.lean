import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLos

/-! # 单测度超幂的 Δ₀ 初等常值嵌入

将实际常值函数送入原商投影。嵌入图由唯一值收集得到，初等性由有界
绝对性及逐点 Łoś 等价给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theoremₛ dj_const_class_unique_l (Z : M.Models ZF) {D X U G p C x B E}
    (hU : Base_d D U) (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C) (hx : M.mem x X)
    (hb : Dj_const_class_d D p x B) (he : Dj_const_class_d D p x E) : B = E := by
  obtain_dep ⟨f, hf, fv⟩ := hb
  obtain_dep ⟨g, hg, gv⟩ := he
  exact (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hU h hf hg).mpr
    ⟨D, hU.top, fun i hi => ⟨x, hx, fv i hi, gv i hi⟩⟩

theoremₛ dj_const_graph_l (Z) ..
    (cl : Rd_closed_d X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h) :
    ∃ j, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X C ∧
      ∀ x B, Rd_entry_d x B j ↔ M.mem x X ∧ Dj_const_class_d D p x B := by
  let k := ZF.modelsKP Z
  obtainₛ j, hj, spec := ⟪x ∈ X ↦ B ∈ C | Dj_const_class_d(D, p, x, B)⟫ using (kp_pair_l k)
  case total => exact fun x hx => (dj_const_class_exists_l Z cl hD hG h hx).imp fun B h => h.2
  case unique => exact fun x hx B E hB hE => dj_const_class_unique_l Z hU.base h hx hB hE
  case bound =>
    intro x B _ hx
    obtain_dep ⟨f, hf, _⟩ := hx
    exact h.projection.output_mem_of_pairMember hf
  refine ⟨j, ⟨hj, ?_⟩, spec⟩
  intro x y B hx hy
  obtain_dep ⟨hx, f, hf, fv⟩ := (spec x B).mp hx
  obtain_dep ⟨hy, g, hg, gv⟩ := (spec y B).mp hy
  obtain_dep ⟨A, hA, same⟩ := (rp_kernel_l (kp_pair_l k) Z.1 hU.base h hf hg).mp rfl
  obtain_dep ⟨i, hi⟩ := hU.proper A hA
  obtain_dep ⟨v, hv, hif, hig⟩ := same i hi
  have hiD := hU.base.bounds A hA i hi
  have fnf := h.functions f (h.projection.input_mem_of_pairMember hf)
  have fng := h.functions g (h.projection.input_mem_of_pairMember hg)
  balance [Eq.trans, fnf.2.2, fv, fng.2.2, gv]

/-- 任意闭有界公式沿同一个实际常值图保持并反映。 -/
theoremₛ dj_const_delta_l (Z) {U a X D R c G p C T j}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD) (hU : Sf_ultra_d X D U)
    (hG)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (graph : ∀ x B, Rd_entry_d x B j ↔ M.mem x X ∧ Dj_const_class_d D p x B)
    {n} {φ} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (ρ : Env (rt_model_l X ⟨⟨D, hD⟩⟩) n) (η : Env (Dj_quotient_l Z h) n)
    (rep : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let K := ZF.models_kpi_l Z
  let ξ : Env M n := ⟨fun i => (ρ.bound i).val, fun i => (ρ.free i).val⟩
  have absol : Formula.satisfies ρ φ ↔ Formula.satisfies ξ φ :=
    rt_model_delta_l (ja_value_trans_l K hX) ⟨⟨D, hD⟩⟩ hd ρ
  have ex i := ((graph _ _).mp (rep i)).2
  let f : Fin n → M.Domain := fun i => Classical.choose (ex i)
  have link i : Rd_entry_d (f i) (η.bound i).val p := (Classical.choose_spec (ex i)).1
  have value i t (ht : M.mem t D) : Rd_entry_d t (ξ.bound i) (f i) := (Classical.choose_spec (ex i)).2 t ht
  have fn i := h.map.functions (f i) (h.map.projection.input_mem_of_pairMember (link i))
  have atpoint i (hi : M.mem i D) : Dj_point_d f φ i ↔ Formula.satisfies ξ φ :=
    (dj_point_env_l fn hi ξ.bound (fun j => value j i hi) φ).trans (Formula.closed_env_l φ hc rfl)
  have large : Dj_holds_d U f φ ↔ Formula.satisfies ξ φ := by
    constructor
    · rintro ⟨B, hB, read⟩
      obtain_dep ⟨i, hi⟩ := hU.proper B hB
      exact (atpoint i (hU.base.bounds B hB i hi)).mp (read i hi)
    · exact fun h => ⟨D, hU.base.top, fun i hi => (atpoint i hi).mpr h⟩
  exact absol.trans (large.symm.trans (dj_los_delta_l Z oa hX hD hU hG h hr hd hc f η link).symm)

end YesMetaZFC.SetTheory.InnerModel
