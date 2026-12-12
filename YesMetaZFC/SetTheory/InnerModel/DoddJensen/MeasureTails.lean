import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureNormality

/-! # 一步超幂保存尾段

先在原层收集所有尾段，再从这一集合截取测度迹。有界传递便为临界点像下的
每个元素给出一个新测度的大尾段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Dj_local_tails_d / dj_local_tails_m (D P) in M :=
  ⟪∀ x ∈ D, ∃ A ∈ P, ∀ i ∈ A, x ∈ i⟫

/-- 用同一个真值关系的纤维收集全部尾段，且整个族属于原层。 -/
theorem dj_tail_pool_l (k : M.Models KP) {X D B : M.Domain} (cl : Rd_closed_d X)
    (hB : M.mem B X) (tb : M.TransitiveSet B) (hDB : M.mem D B) :
    ∃ L, M.mem L X ∧ ∀ x, M.mem x D → ∃ A, M.mem A L ∧ ∀ i, M.mem i A ↔ M.mem i D ∧ M.mem x i := by
  let φ : Formula 1 3 := .conj (.mem (.bound 0) (.bound 2)) (.mem (.bound 1) (.bound 0))
  obtain_dep ⟨R, hR, rt⟩ := rt_delta_l k cl hB tb ⟨⟨D, hDB⟩⟩ (n := 2) φ
    (by simp [φ, Definitional.Formula.FreeClosed]) (.conj (.mem ..) (.mem ..)) id
  have read (e : Rt_env B 2) : Formula.satisfies (⟨fun i => (e (id i)).val, fun _ => (e 0).val⟩ : Env M 3) φ ↔
      M.mem (e 0).val (e 2).val ∧ M.mem (e 1).val (e 0).val := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    rfl
  have rt := Rt_table_d.congr_l rt read
  obtain_dep ⟨P, hP, prod⟩ := cl.exists_l k .prod hB hB hB
  obtain_dep ⟨L, hL, fib⟩ := cl.exists_l k .fibers hR hP hR
  refine ⟨L, hL, fun x hx => ?_⟩
  have hxB := tb D hDB x hx
  let e : Rt_env B 1 := Fin.cases ⟨x, hxB⟩ (fun _ => ⟨D, hDB⟩)
  obtain ⟨q, hq⟩ := (kp_pair_l k).total x D
  obtain_dep ⟨A, ha⟩ := rd_fiber_exists_l k R q
  refine ⟨A, (fib A).mpr ⟨q, (prod q).mpr ⟨x, D, hxB, hDB, hq⟩, ha⟩, fun i => ?_⟩
  exact ((rt.fiber_l k e ⟨D, hq, rfl⟩).mp ha i).trans
    ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨tb D hDB i hi.1, hi⟩⟩

theorem dj_local_tails_l {X D U L P : M.Domain} (tx : M.TransitiveSet X) (hL : M.mem L X)
    (hU : Sf_ultra_d X D U) (hp : Ra_cut_d U L P)
    (tails : ∀ x, M.mem x D → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (pool : ∀ x, M.mem x D → ∃ A, M.mem A L ∧ ∀ i, M.mem i A ↔ M.mem i D ∧ M.mem x i) :
    Dj_local_tails_d D P := by
  intro x hx
  obtain_dep ⟨A, ha, tail⟩ := tails x hx
  obtain_dep ⟨V, hv, spec⟩ := pool x hx
  have big := hU.upward A V ha (tx L hL V hv) (fun i hi => ((spec i).mp hi).1)
    (fun i hi => (spec i).mpr ⟨hU.base.bounds A ha i hi, tail i hi⟩)
  exact ⟨V, hp.2 V hv big, fun i hi => ((spec i).mp hi).2⟩

theorem dj_real_tails_l (Z : M.Models ZF) {U a X D R c G p C T Y F V d : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (hd : Dj_real_const_d D p F D d)
    (tails : ∀ x, M.mem x D → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i) :
    ∀ x, M.mem x d → ∃ A, M.mem A V ∧ ∀ i, M.mem i A → M.mem x i := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := ja_value_closed_l K oa hX
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨B, hB, tb, hDB⟩ := ja_transitive_enclosure_l Z hX hD
  obtain_dep ⟨L, hL, pool⟩ := dj_tail_pool_l k cl.1 hB tb hDB
  obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k U L
  have hP := cl.2 L hL P hp
  obtain_dep ⟨Q, _, hq⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hP
  have src := dj_local_tails_l tx hL hU hp tails pool
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => P), fun _ => D⟩
  let η : Env M 2 := ⟨Fin.cases d (fun _ => Q), fun _ => d⟩
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF
    (φ := dj_local_tails_m (.bound 0) (.bound 1)) (.forallMem _ (.existsMem _ (.forallMem _ (.mem ..))))
    (dj_local_tails_m_freeClosed _ _ rfl rfl) ρ η (Fin.cases hD (fun _ => hP)) (Fin.cases hd (fun _ => hq))
  have tar : Dj_local_tails_d d Q := (dj_local_tails_sat_l η _ _).mp (tr.mp ((dj_local_tails_sat_l ρ _ _).mpr src))
  have sub := dj_real_mark_sup_l Z oa hX hD hU hG h hr hF pred hq (fun i hi => (hp.1 i hi).2)
  intro x hx
  obtain_dep ⟨A, hA, tail⟩ := tar x hx
  exact ⟨A, sub A hA, tail⟩

end YesMetaZFC.SetTheory.InnerModel
