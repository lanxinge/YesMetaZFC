import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.Model.SetTheory.Sigma1Image
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 传递闭包的有限递归与绝对性

从单点集出发，对所有前值取二次并，再并入种子。在 ω 处这既包含原元素，
又对成员封闭。整个递归在模型内进行，因而也适用于模型自己的非标准有限步。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private noncomputable def tc_unary_s (k : Rd_sym) : S1_binary 1 := S1_binary.of_delta0 {
  code := closedₛ rd_graph_m k (.bound 1) (.bound 1) (.bound 1) .newest
  delta0 := deltaₛ rd_graph_delta_l .. }

private theoremₛ tc_unary_sat_l (k : M.Models KP) (r : Rd_sym) (ρ : Env M 1) (F R : M.Domain) :
    (tc_unary_s r).schema.denote ρ F R ↔ Rd_fun_d r F F F R := by
  rw [tc_unary_s, S1_binary.of_delta0_sat_l]
  exact readₛ rd_graph_sat_l k ..

private noncomputable def tc_op_s : S1_binary 1 :=
  (tc_unary_s .range).comp ((tc_unary_s .union).comp ((tc_unary_s .union).comp Relative.ja_join_s))

private theoremₛ tc_op_sat_l (k ρ) (F Y : M.Domain) :
    tc_op_s.schema.denote ρ F Y ↔ ∃ R, Rd_fun_d .range F F F R ∧ ∃ B, Rd_fun_d .union R R R B ∧
      ∃ C, Rd_fun_d .union B B B C ∧ ∀ t, M.mem t Y ↔ M.mem t (ρ.bound 0) ∨ M.mem t C := by
  simp only [tc_op_s, S1_binary.comp_sat_l k, tc_unary_sat_l k, Relative.ja_join_sat_l]

private theoremₛ tc_op_total_l (k ρ F) :
    ∃ Y, tc_op_s.schema.denote ρ F Y := by
  obtain_dep ⟨R, hR⟩ := rd_fun_exists_l k .range F F F
  obtainₛ B, hB := ⟪⋃R⟫
  obtainₛ C, hC := ⟪⋃B⟫
  obtainₛ Y, hY := ⟪(ρ.bound 0) ∪ C⟫
  exact ⟨Y, (tc_op_sat_l k ..).mpr ⟨R, hR, B, hB, C, hC, hY⟩⟩

private theoremₛ tc_op_det_l (k ρ) (F Y Z : M.Domain)
    (hy : tc_op_s.schema.denote ρ F Y) (hz : tc_op_s.schema.denote ρ F Z) : Y = Z := by
  obtain_dep ⟨R, hR, B, hB, C, hC, hY⟩ := (tc_op_sat_l k ..).mp hy
  obtain_dep ⟨R', hR', B', hB', C', hC', hZ⟩ := (tc_op_sat_l k ..).mp hz
  obtain rfl := rd_fun_unique_l k.1 hR hR'
  obtain rfl := rd_fun_unique_l k.1 hB hB'
  obtain rfl := rd_fun_unique_l k.1 hC hC'
  exact k.1.eq_of_same_members Y Z fun t => (hY t).trans (hZ t).symm

private def tc_env_l (S : M.Domain) : Env M 1 := ⟨fun _ => S, fun _ => S⟩

private set_predicate Tc_run_d / tc_run_m (S a Y) in M :=
  ⟪binary_pred_anchor_l[(rc_value_s tc_op_s).schema] (constₛ(1,S), a, Y, S)⟫

private theoremₛ tc_run_exists_l (K : M.Models KPi) (S a : M.Domain) : ∃ Y, Tc_run_d S a Y := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨Y, hY⟩ := rc_value_exists_l K tc_op_s (tc_env_l S) (tc_op_total_l k _) (tc_op_det_l k _) a
  exact ⟨Y, (rc_value_sat_l k.1 ..).mpr hY⟩

private theoremₛ tc_run_mem_l (K) {S a Y} (hY : Tc_run_d S a Y) (t : M.Domain) :
    M.mem t Y ↔ M.mem t S ∨ ∃ b, M.mem b a ∧ ∃ V, Tc_run_d S b V ∧ ∃ z, M.mem z V ∧ M.mem t z := by
  let k := (KPi.models_iff_l.mp K).1
  have val i U : Tc_run_d S i U ↔ Rc_value_d tc_op_s (tc_env_l S) i U := rc_value_sat_l k.1 ..
  obtain_dep ⟨F, _, hF, read⟩ := rc_value_equation_l K tc_op_s (tc_env_l S) (tc_op_det_l k _) ((val a Y).mp hY)
  obtain_dep ⟨R, hR, B, hB, C, hC, hYC⟩ := (tc_op_sat_l k ..).mp hF
  refine (hYC t).trans (or_congr Iff.rfl ((hC t).trans ?_))
  constructor
  · rintro ⟨z, hz, tz⟩
    obtain_dep ⟨V, hVR, hzV⟩ := (hB z).mp hz
    obtain_dep ⟨b, hb⟩ := (hR V).mp hVR
    obtain_dep ⟨ha, hV⟩ := (read b V).mp hb
    exact ⟨b, ha, V, (val b V).mpr hV, z, hzV, tz⟩
  · rintro ⟨b, hb, V, hV, z, hz, tz⟩
    exact ⟨z, (hB z).mpr ⟨V, (hR V).mpr ⟨b, (read b V).mpr ⟨hb, (val b V).mp hV⟩⟩, hz⟩, tz⟩

private theoremₛ tc_run_spec_l (K) {S a T x} (lim : M.IsLimitOrdinal a)
    (hS : Pair_d M S x x) (hT : Tc_run_d S a T) : Tc_d x T := by
  have only t : M.mem t S ↔ t = x := (hS t).trans ⟨fun h => h.elim id id, Or.inl⟩
  refine ⟨?_, (tc_run_mem_l K hT x).mpr (.inl ((only x).mpr rfl)), ?_⟩
  · intro y hy z hz
    obtain_dep ⟨b, hb, V, hV, hyV⟩ : ∃ b, M.mem b a ∧ ∃ V, Tc_run_d S b V ∧ M.mem y V := by
      rcases (tc_run_mem_l K hT y).mp hy with h | ⟨i, hi, U, hU, w, hw, hyw⟩
      · obtain_dep ⟨b, hb⟩ := lim.2.1
        obtain_dep ⟨V, hV⟩ := tc_run_exists_l K S b
        exact ⟨b, hb, V, hV, (tc_run_mem_l K hV y).mpr (.inl h)⟩
      · obtain_dep ⟨b, hb, ib⟩ := lim.2.2 i hi
        obtain_dep ⟨V, hV⟩ := tc_run_exists_l K S b
        exact ⟨b, hb, V, hV, (tc_run_mem_l K hV y).mpr (.inr ⟨i, ib, U, hU, w, hw, hyw⟩)⟩
    exact (tc_run_mem_l K hT z).mpr (.inr ⟨b, hb, V, hV, y, hyV, hz⟩)
  · intro A tr hx
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => S), fun _ => S⟩
    let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
      (tc_run_m (.bound 3) (.bound 1) .newest) (Formula.subset .newest (.bound 2))) }
    have sat b : φ.denote ρ b ↔ ∀ V, Tc_run_d S b V → M.MemberSubset V A := by
      simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        tc_run_sat_l, Formula.satisfies_subset_iff]
      rfl
    apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) T hT
    intro b ih
    refine (sat b).mpr (fun V hV t ht => ?_)
    rcases (tc_run_mem_l K hV t).mp ht with h | ⟨i, hi, U, hU, w, hw, htw⟩
    · exact ((only t).mp h).symm ▸ hx
    · balance [tr, ((sat i).mp (ih i hi) U hU w hw)]

/-- 在 KP 加成员归纳中沿内部 ω 递归即可构造传递闭包。 -/
theoremₛ KPi.tc_exists_l (K) (x : M.Domain) : ∃ T, Tc_d x T := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨w, hw, _⟩ := KPi.exists_omega_l K
  obtainₛ S, hs := ⟪{x, x}⟫
  obtain_dep ⟨T, ht⟩ := tc_run_exists_l K S w
  exact ⟨T, tc_run_spec_l K (hw.isLimitOrdinal k) hs ht⟩

theoremₛ Tc_d.image_l (K) (L : N.Models KPi) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {x T} (h : Tc_d x T) : Tc_d (e x) (e T) := by
  let k := (KPi.models_iff_l.mp K).1
  let l := (KPi.models_iff_l.mp L).1
  obtain_dep ⟨w, hw, _⟩ := KPi.exists_omega_l K
  obtainₛ S, hS := ⟪{x, x}⟫
  obtain_dep ⟨V, hV⟩ := tc_run_exists_l K S w
  obtain rfl := tc_unique_l k.1 h (tc_run_spec_l K (hw.isLimitOrdinal k) hS hV)
  exact tc_run_spec_l L ((KP.kp_limit_image_l k l e inj full).mp (hw.isLimitOrdinal k))
    (Model.Forcing.Internal.image_pair_l e full hS) ((rc_value_s tc_op_s).denote_image_l e inj full (tc_env_l S) hV)

end YesMetaZFC.SetTheory
