import YesMetaZFC.SetTheory.InnerModel.ProofCode.Minimum.Formula
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Order
/-! # 由最小 J 构造码得到 L 对象的全局良序

对象按其唯一最小码名排序。所有码名选择均由关系定理提供，不引入不可计算
的选择函数，也不要求背景模型的序数或自然数外部良基。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Lo_lt_d (x y : M.Domain) : Prop := ∃ v w, Pm_min_d v x ∧ Pm_min_d w y ∧ Pn_lt_d v w

theorem lo_domain_l (hM : M.Models KPi) {x y : M.Domain} (h : Lo_lt_d x y) : L_d x ∧ L_d y := by
  obtain_dep ⟨v, w, hv, hw, _⟩ := h
  exact ⟨(pm_min_iff_l hM x).mpr ⟨v, hv⟩, (pm_min_iff_l hM y).mpr ⟨w, hw⟩⟩

theorem lo_irrefl_l (hM : M.Models KPi) (x : M.Domain) : ¬ Lo_lt_d x x := by
  rintro ⟨v, w, hv, hw, h⟩
  have he := pm_min_unique_l hM hv hw; subst w
  exact pn_irrefl_l hM hv.valid_l h

theorem lo_trans_l (hM : M.Models KPi) {x y z : M.Domain} (hxy : Lo_lt_d x y) (hyz : Lo_lt_d y z) : Lo_lt_d x z := by
  obtain_dep ⟨v, w, hv, hw, h⟩ := hxy
  obtain_dep ⟨w', t, hw', ht, g⟩ := hyz
  have he := pm_min_unique_l hM hw hw'; subst w'
  exact ⟨v, t, hv, ht, pn_trans_l hM hv.valid_l hw.valid_l ht.valid_l h g⟩

theorem lo_compare_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : L_d y) : x = y ∨ Lo_lt_d x y ∨ Lo_lt_d y x := by
  obtain_dep ⟨v, hv⟩ := pm_min_exists_l hM hx
  obtain_dep ⟨w, hw⟩ := pm_min_exists_l hM hy
  rcases pn_compare_l hM hv.valid_l hw.valid_l with he | he | he
  · subst w; exact Or.inl (pn_eval_unique_l hM hv.1 hw.1)
  · exact Or.inr (Or.inl ⟨v, w, hv, hw, he⟩)
  · exact Or.inr (Or.inr ⟨w, v, hw, hv, he⟩)

theorem lo_min_l (hM : M.Models KPi) {X : M.Domain} (hx : ∀ x, M.mem x X → L_d x) (hn : ∃ x, M.mem x X) :
    Po_min_d Lo_lt_d X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := jh_env_l X
  obtain_dep ⟨V, hv⟩ := KP.s1_image_l hKP pm_min_s ρ X
    (fun x hxX => (pm_min_exists_l hM (hx x hxX)).imp (fun v hv => (pm_min_sat_l hM ρ x v).mpr hv))
    (fun x _ v w hv hw => pm_min_unique_l hM ((pm_min_sat_l hM ρ x v).mp hv) ((pm_min_sat_l hM ρ x w).mp hw))
  have hV v : M.mem v V ↔ ∃ x, M.mem x X ∧ Pm_min_d v x :=
    (hv v).trans (exists_congr fun x => and_congr_right fun _ => pm_min_sat_l hM ρ x v)
  have nonempty : ∃ v, M.mem v V := by
    obtain_dep ⟨x, hxX⟩ := hn
    obtain_dep ⟨v, hv⟩ := pm_min_exists_l hM (hx x hxX)
    exact ⟨v, (hV v).mpr ⟨x, hxX, hv⟩⟩
  obtain_dep ⟨v, hvV, hmin⟩ := pn_min_l hM (fun v hvV => ((hV v).mp hvV).elim (fun _ h => h.2.valid_l)) nonempty
  obtain_dep ⟨x, hxX, hvx⟩ := (hV v).mp hvV
  refine ⟨x, hxX, fun y hyX => ?_⟩
  obtain_dep ⟨w, hwy⟩ := pm_min_exists_l hM (hx y hyX)
  rcases hmin w ((hV w).mpr ⟨y, hyX, hwy⟩) with he | he
  · subst w; exact Or.inl (pn_eval_unique_l hM hvx.1 hwy.1)
  · exact Or.inr ⟨v, w, hvx, hwy, he⟩

noncomputable def lo_lt_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <|
        .conj (pm_min_s.matrix_m Fin.elim0 (.bound 7) (.bound 4) (.bound 2)) <|
          .conj (pm_min_s.matrix_m Fin.elim0 (.bound 6) (.bound 3) (.bound 1))
            (pn_lt_s.matrix_m Fin.elim0 (.bound 4) (.bound 3) .newest)
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (pm_min_s.matrix.delta0.bind_l _) (.conj (pm_min_s.matrix.delta0.bind_l _) (pn_lt_s.matrix.delta0.bind_l _))))))) }

theorem lo_lt_sat_l (hM : M.Models KPi) (ρ : Env M 0) (x y : M.Domain) : lo_lt_s.schema.denote ρ x y ↔ Lo_lt_d x y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [S1_binary.sat_l]
  simp only [schema_read, lo_lt_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    po_matrix_env_l pm_min_s ρ, po_matrix_env_l pn_lt_s ρ]
  change (∃ T v, M.mem v T ∧ ∃ w, M.mem w T ∧ ∃ V, M.mem V T ∧ ∃ W, M.mem W T ∧ ∃ Q, M.mem Q T ∧
    pm_min_s.matrix_binary.toBinarySchema.denote (ρ.push x) v V ∧
      pm_min_s.matrix_binary.toBinarySchema.denote (ρ.push y) w W ∧ pn_lt_s.matrix_binary.toBinarySchema.denote (ρ.push v) w Q) ↔ _
  constructor
  · rintro ⟨T, v, _, w, _, V, _, W, _, Q, _, hv, hw, h⟩
    exact ⟨v, w, (pm_min_sat_l hM ρ x v).mp ((pm_min_s.sat_l ρ x v).mpr ⟨V, hv⟩),
      (pm_min_sat_l hM ρ y w).mp ((pm_min_s.sat_l ρ y w).mpr ⟨W, hw⟩),
        (pn_lt_sat_l hKP ρ v w).mp ((pn_lt_s.sat_l ρ v w).mpr ⟨Q, h⟩)⟩
  · rintro ⟨v, w, hv, hw, h⟩
    obtain_dep ⟨V, hv⟩ := (pm_min_s.sat_l ρ x v).mp ((pm_min_sat_l hM ρ x v).mpr hv)
    obtain_dep ⟨W, hw⟩ := (pm_min_s.sat_l ρ y w).mp ((pm_min_sat_l hM ρ y w).mpr hw)
    obtain_dep ⟨Q, h⟩ := (pn_lt_s.sat_l ρ v w).mp ((pn_lt_sat_l hKP ρ v w).mpr h)
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [v, w, V, W, Q]
    exact_pack ⟨T, v, (ht v (by simp)).2, w, (ht w (by simp)).2, V, (ht V (by simp)).2,
      W, (ht W (by simp)).2, Q, (ht Q (by simp)).2, hv, hw, h⟩

set_predicate Lo_lt_syntax_d / lo_lt_m (x y) in M satisfies lo_lt_anchor_read_l :=
  ⟪binary_pred_anchor_l[lo_lt_s.schema] (rowₛ[], x, y, x)⟫
theorem lo_lt_formula_l (hM : M.Models KPi) {n} (ρ : Env M n) (x y : Term n) :
    Formula.satisfies ρ (lo_lt_m x y) ↔ Lo_lt_d (x.eval ρ) (y.eval ρ) := by
  rw [lo_lt_m, binary_pred_sat_l, lo_lt_sat_l hM]

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Order

section _merged_1_Initial
/-! # L 对象初段的集合化及 Σ₁ 函数图

一个对象的前驱集合，恰好是其最小码名初段的完整求值像。不同码名同值时，
最小代表不会变晚，因而像中没有多余对象，也没有遗漏任何前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem pm_min_le_l (hM : M.Models KPi) {v u x : M.Domain} (hv : Pm_min_d v x) (hu : Pn_eval_d u x) : v = u ∨ Pn_lt_d v u := by
  rcases pn_compare_l hM hv.valid_l (pn_eval_domain_l hu) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hv.2 u hu h).elim

theorem lo_predecessor_iff_l (hM : M.Models KPi) {v x I : M.Domain} (hv : Pm_min_d v x) (hi : Pi_initial_d v I) (y : M.Domain) :
    Lo_lt_d y x ↔ ∃ u, M.mem u I ∧ Pn_eval_d u y := by
  constructor
  · rintro ⟨u, w, hu, hw, hlt⟩
    have he := pm_min_unique_l hM hw hv; subst w
    exact ⟨u, (hi.2 u).mpr ⟨hu.valid_l, hlt⟩, hu.1⟩
  · rintro ⟨u, huI, huy⟩
    obtain_dep ⟨w, hw⟩ := pm_min_exists_l hM ((pn_cover_l hM y).mpr ⟨u, huy⟩)
    obtain_dep ⟨hu, huv⟩ := (hi.2 u).mp huI
    refine ⟨w, v, hw, hv, ?_⟩
    exact (pm_min_le_l hM hw huy).elim (fun he => he.symm ▸ huv)
      (fun hwu => pn_trans_l hM hw.valid_l hu hv.valid_l hwu huv)

theorem pn_eval_image_sat_l (hM : M.Models KPi) {I Y : M.Domain} (hi : ∀ u, M.mem u I → Pn_valid_d u) (ρ : Env M 0) :
    pn_eval_s.image.schema.denote ρ I Y ↔ ∀ y, M.mem y Y ↔ ∃ u, M.mem u I ∧ Pn_eval_d u y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [S1_binary.image_sat_l hKP _ _ _ _
    (fun u hu => (pn_eval_total_l hM (hi u hu)).imp (fun y hy => (pn_eval_sat_l hKP ρ u y).mpr hy))
    (fun u _ y z hy hz => pn_eval_unique_l hM ((pn_eval_sat_l hKP ρ u y).mp hy) ((pn_eval_sat_l hKP ρ u z).mp hz))]
  simp only [pn_eval_sat_l hKP]

noncomputable def Lo_initial_d (x Y : M.Domain) : Prop := L_d x ∧ ∀ y, M.mem y Y ↔ Lo_lt_d y x
noncomputable def lo_initial_s : S1_binary 0 := pm_min_s.comp (pi_initial_s.comp pn_eval_s.image)

theorem lo_initial_exists_l (hM : M.Models KPi) {x : M.Domain} (hx : L_d x) : ∃ Y, Lo_initial_d x Y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := jh_env_l x
  obtain_dep ⟨v, hv⟩ := pm_min_exists_l hM hx
  obtain_dep ⟨I, hi⟩ := pi_initial_exists_l hM hv.valid_l
  obtain_dep ⟨Y, hy⟩ := KP.s1_image_l hKP pn_eval_s ρ I
    (fun u hu => (pn_eval_total_l hM ((hi.2 u).mp hu).1).imp (fun y hy => (pn_eval_sat_l hKP ρ u y).mpr hy))
    (fun u _ y z hy hz => pn_eval_unique_l hM ((pn_eval_sat_l hKP ρ u y).mp hy) ((pn_eval_sat_l hKP ρ u z).mp hz))
  refine ⟨Y, hx, fun y => (hy y).trans ?_⟩
  exact (exists_congr fun u => and_congr_right fun _ => pn_eval_sat_l hKP ρ u y).trans (lo_predecessor_iff_l hM hv hi y).symm

theorem lo_initial_unique_l (hE : Extensional M) {x Y Z : M.Domain} (hy : Lo_initial_d x Y) (hz : Lo_initial_d x Z) : Y = Z :=
  hE.eq_of_same_members Y Z (fun y => (hy.2 y).trans (hz.2 y).symm)

theorem lo_initial_sat_l (hM : M.Models KPi) (ρ : Env M 0) (x Y : M.Domain) :
    lo_initial_s.schema.denote ρ x Y ↔ Lo_initial_d x Y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [lo_initial_s, S1_binary.comp_sat_l hKP]
  simp only [pm_min_sat_l hM, S1_binary.comp_sat_l hKP, pi_initial_sat_l hM]
  constructor
  · rintro ⟨v, hv, I, hi, hY⟩
    have hy := (pn_eval_image_sat_l hM (fun u hu => ((hi.2 u).mp hu).1) ρ).mp hY
    exact ⟨(pm_min_iff_l hM x).mpr ⟨v, hv⟩, fun y => (hy y).trans (lo_predecessor_iff_l hM hv hi y).symm⟩
  · intro hY
    obtain_dep ⟨v, hv⟩ := pm_min_exists_l hM hY.1
    obtain_dep ⟨I, hi⟩ := pi_initial_exists_l hM hv.valid_l
    exact ⟨v, hv, I, hi, (pn_eval_image_sat_l hM (fun u hu => ((hi.2 u).mp hu).1) ρ).mpr
      (fun y => (hY.2 y).trans (lo_predecessor_iff_l hM hv hi y))⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Initial
