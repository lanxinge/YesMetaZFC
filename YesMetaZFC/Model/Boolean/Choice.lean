import YesMetaZFC.Model.Boolean.Equality
import YesMetaZFC.Model.Boolean.ChainFixedPoint
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Boolean.Closure

section _merged_0_Selection
/-! # 模布尔等同的选择系数

不断把尚未覆盖的名称部分加入系数，链极限逐点取上确界。
不动点覆盖原族，且不同指标的系数在名称等同的部分不相交；无需预选名称的良序。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B) {ι : Type u}

/-- 对带权名称族作模等同的不交细化，同时保留每个名称的全部覆盖。 -/
theorem selection (F : ι → BV_graph.{u, u} B) (w : ι → B) :
    ∃ q : ι → B,
      (∀ i, 𝔹.le (q i) (w i)) ∧
      (∀ i j, i ≠ j → 𝔹.le (𝔹.meet (q i) (q j)) (𝔹.neg (bv_eq 𝔹 (F i) (F j)))) ∧
      (∀ i, 𝔹.le (w i) (𝔹.iSup (fun j => 𝔹.meet (q j) (bv_eq 𝔹 (F i) (F j))))) := by
  classical
  let R := (𝔹.toSup_order.pi ι).toCS
  let V (q : ι → B) := (∀ i, 𝔹.le (q i) (w i)) ∧
    ∀ i j, i ≠ j → 𝔹.le (𝔹.meet (q i) (q j)) (𝔹.neg (bv_eq 𝔹 (F i) (F j)))
  let c (q : ι → B) (i : ι) := 𝔹.iSup (fun j => 𝔹.meet (q j) (bv_eq 𝔹 (F i) (F j)))
  have hqc (q : ι → B) (i : ι) : 𝔹.le (q i) (c q i) := by
    simpa only [eq_refl, BA_alg.meet_top] using
      𝔹.le_iSup (fun j => 𝔹.meet (q j) (bv_eq 𝔹 (F i) (F j))) i
  have step (q : ι → B) : ∃ r, R.le q r ∧ (V q → V r) ∧
      (r = q → ∀ i, 𝔹.le (w i) (c q i)) := by
    by_cases h : ∀ i, 𝔹.le (w i) (c q i)
    · exact ⟨q, R.le_refl _, id, fun _ => h⟩
    · have hex : ∃ i, ¬ 𝔹.le (w i) (c q i) := Classical.not_forall.mp h
      obtain ⟨i, hi⟩ := hex
      let d := 𝔹.meet (w i) (𝔹.neg (c q i))
      let r (j : ι) := if j = i then 𝔹.join (q j) d else q j
      have hd (j : ι) : 𝔹.le (𝔹.meet d (q j)) (𝔹.neg (bv_eq 𝔹 (F i) (F j))) := by
        apply (𝔹.le_imp_iff _ _ _).mpr
        rw [𝔹.meet_assoc]
        apply (𝔹.le_imp_iff _ _ _).mp
        exact 𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.neg_antitone
          (𝔹.le_iSup (fun k => 𝔹.meet (q k) (bv_eq 𝔹 (F i) (F k))) j))
      refine ⟨r, ?_, ?_, ?_⟩
      · intro j; dsimp [r]; split <;> first | exact 𝔹.le_join_left _ _ | exact 𝔹.le_refl _
      · intro hv
        have hn (j : ι) (hij : i ≠ j) :
            𝔹.le (𝔹.meet (𝔹.join (q i) d) (q j)) (𝔹.neg (bv_eq 𝔹 (F i) (F j))) := by
          rw [← 𝔹.le_imp_iff, 𝔹.join_le_iff]
          exact ⟨(𝔹.le_imp_iff _ _ _).mpr (hv.2 i j hij), (𝔹.le_imp_iff _ _ _).mpr (hd j)⟩
        constructor
        · intro j; dsimp [r]; split
          · next hji => subst j; exact (𝔹.join_le_iff _ _ _).mpr ⟨hv.1 i, 𝔹.meet_le_left _ _⟩
          · exact hv.1 j
        · intro j k hjk
          by_cases hj : j = i
          · subst j; simpa only [r, ite_eq_left rfl, ite_eq_right (Ne.symm hjk)] using hn k hjk
          · by_cases hk : k = i
            · subst k
              rw [show r j = q j from ite_eq_right hj, show r i = 𝔹.join (q i) d from ite_eq_left rfl,
                𝔹.meet_comm, eq_symm 𝔹 (F j) (F i)]
              exact hn j (Ne.symm hjk)
            · simpa only [r, ite_eq_right hj, ite_eq_right hk] using hv.2 j k hjk
      · intro he
        apply False.elim
        apply hi
        apply (𝔹.le_iff_meet_neg _ _).mpr
        have hdi : 𝔹.le d (q i) := by
          have hr : 𝔹.le d (r i) := by simp only [r, ite_eq_left rfl]; exact 𝔹.le_join_right _ _
          rwa [he] at hr
        have hz := 𝔹.le_meet (𝔹.le_trans hdi (hqc q i)) (𝔹.meet_le_right (w i) (𝔹.neg (c q i)))
        simpa only [𝔹.meet_neg] using hz
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice step
  have hV (q : ι → B) (hq : FP_stage R g q) : V q := by
    induction hq with
    | bot => exact ⟨fun _ => 𝔹.bot_le _, fun _ _ _ => by
        change 𝔹.le (𝔹.meet 𝔹.bot 𝔹.bot) _; rw [𝔹.bot_meet]; exact 𝔹.bot_le _⟩
    | @step q _ ih => exact (hg q).2.1 ih
    | sup p _ hc ih =>
      constructor
      · intro i; exact (𝔹.iSup_le_iff _ _).mpr (fun q => (ih q.1 q.2).1 i)
      · intro i j hij
        change 𝔹.le (𝔹.meet (𝔹.iSup (fun q : {q // p q} => q.1 i))
          (𝔹.iSup (fun q : {q // p q} => q.1 j))) _
        rw [𝔹.meet_iSup, 𝔹.iSup_le_iff]
        intro q
        rw [𝔹.meet_comm, 𝔹.meet_iSup, 𝔹.iSup_le_iff]
        intro r
        rw [𝔹.meet_comm]
        rcases hc q.1 r.1 q.2 r.2 with h | h
        · exact 𝔹.le_trans (𝔹.meet_mono (𝔹.le_refl _) (h j)) ((ih r.1 r.2).2 i j hij)
        · exact 𝔹.le_trans (𝔹.meet_mono (h i) (𝔹.le_refl _)) ((ih q.1 q.2).2 i j hij)
  obtain_dep ⟨q, hq, he, _⟩ := R.stage_max g (fun q => (hg q).1)
  exact ⟨q, (hV q hq).1, (hV q hq).2, (hg q).2.2 he⟩

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_0_Selection

section _merged_1_Foundation
/-! # 布尔值基础公理

在“没有极小成员”的布尔部分，沿任意呈现图归纳排除其每个节点属于给定集合。
因此该部分也不含任何成员，得到原基础公理的完整真值不等式。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B)

noncomputable def nonempty_value (G : BV_graph.{u, u} B) : B :=
  𝔹.iSup (fun H : BV_graph.{u, u} B => bv_mem 𝔹 H G)

noncomputable def minimal (G H : BV_graph.{u, u} B) : B :=
  𝔹.iInf (fun K : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 K G) (𝔹.neg (bv_mem 𝔹 K H)))

theorem foundation (G : BV_graph.{u, u} B) :
    𝔹.le (nonempty_value 𝔹 G)
      (𝔹.iSup (fun H : BV_graph.{u, u} B => 𝔹.meet (bv_mem 𝔹 H G) (minimal 𝔹 G H))) := by
  let d := 𝔹.iSup (fun H : BV_graph.{u, u} B => 𝔹.meet (bv_mem 𝔹 H G) (minimal 𝔹 G H))
  let c := 𝔹.neg d
  have h (H : BV_graph.{u, u} B) : 𝔹.le c (𝔹.neg (bv_mem 𝔹 H G)) := by
    have ha (a : H.Domain) : 𝔹.le c (𝔹.neg (bv_mem 𝔹 (H.at_node a) G)) := by
      induction a using H.wf.induction with
      | h a ih =>
        have hb := (bounded_all 𝔹 (H.at_node a) _ (stable_neg 𝔹 (stable_elem 𝔹 G)) c).mpr
          (fun b => 𝔹.le_trans (𝔹.meet_le_left _ _) (ih b b.2))
        have hm : 𝔹.le c (minimal 𝔹 G (H.at_node a)) := by
          apply (𝔹.le_iInf_iff _ _).mpr
          intro K
          apply (𝔹.le_imp_neg_iff _ _ _).mp
          exact 𝔹.le_trans hb (𝔹.iInf_le _ K)
        have hd : 𝔹.le (𝔹.meet c (bv_mem 𝔹 (H.at_node a) G)) d :=
          𝔹.le_trans (𝔹.le_meet (𝔹.meet_le_right _ _) (𝔹.le_trans (𝔹.meet_le_left _ _) hm))
            (𝔹.le_iSup (fun K : BV_graph.{u, u} B =>
              𝔹.meet (bv_mem 𝔹 K G) (minimal 𝔹 G K)) (H.at_node a))
        apply (𝔹.le_imp_iff _ _ _).mpr
        have hz := 𝔹.le_meet hd (𝔹.meet_le_left c (bv_mem 𝔹 (H.at_node a) G))
        simpa only [c, BA_alg.meet_neg] using hz
    exact ha H.root
  apply (𝔹.le_iff_meet_neg _ _).mpr
  rw [𝔹.meet_comm, nonempty_value, 𝔹.meet_iSup, 𝔹.iSup_le_iff]
  exact fun H => (𝔹.le_imp_iff _ _ _).mp (h H)

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_1_Foundation

section _merged_2_Choice
/-! # 布尔值选择集

先给每个呈现成员取最大值见证，再用模等同的选择系数消除重复选择。
两两不交的假设只用于排除来自不同、尚不等同成员的两个选择同时落入一个成员。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B)

noncomputable def selects (C G : BV_graph.{u, u} B) : B :=
  𝔹.iSup (fun H : BV_graph.{u, u} B => 𝔹.meet (𝔹.meet (bv_mem 𝔹 H C) (bv_mem 𝔹 H G))
    (𝔹.iInf (fun K : BV_graph.{u, u} B =>
      𝔹.imp (𝔹.meet (bv_mem 𝔹 K C) (bv_mem 𝔹 K G)) (bv_eq 𝔹 K H))))

theorem selects_stable (C : BV_graph.{u, u} B) : Stable 𝔹 (selects 𝔹 C) :=
  stable_sup 𝔹 _ (fun H => stable_meet 𝔹
    (stable_meet 𝔹 (stable_const 𝔹 _) (stable_set 𝔹 H))
    (stable_inf 𝔹 _ (fun K => stable_imp 𝔹
      (stable_meet 𝔹 (stable_const 𝔹 _) (stable_set 𝔹 K)) (stable_const 𝔹 _))))

noncomputable def pairwise_disjoint (G : BV_graph.{u, u} B) : B :=
  𝔹.iInf (fun H : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 H G)
    (𝔹.iInf (fun K : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 K G)
      (𝔹.imp (𝔹.neg (bv_eq 𝔹 H K)) (𝔹.neg (𝔹.iSup (fun J : BV_graph.{u, u} B =>
        𝔹.meet (bv_mem 𝔹 J H) (bv_mem 𝔹 J K))))))))

/-- 非空且两两不交的布尔集合族，在同一布尔条件下有实际选择集。 -/
theorem choice (G : BV_graph.{u, u} B) (c : B)
    (hn : 𝔹.le c (𝔹.iInf (fun H : BV_graph.{u, u} B =>
      𝔹.imp (bv_mem 𝔹 H G) (nonempty_value 𝔹 H))))
    (hd : 𝔹.le c (pairwise_disjoint 𝔹 G)) :
    ∃ C : BV_graph.{u, u} B,
      𝔹.le c (𝔹.iInf (fun H : BV_graph.{u, u} B => 𝔹.imp (bv_mem 𝔹 H G) (selects 𝔹 C H))) := by
  classical
  let F (i : G.Child G.root) := G.at_node i
  let w (i : G.Child G.root) := 𝔹.meet c (G.val i G.root)
  obtain_dep ⟨q, hq, hdis, hcov⟩ := selection 𝔹 F w
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun i => maximum 𝔹
    (fun H : BV_graph.{u, u} B => bv_mem 𝔹 H (F i)) (stable_elem 𝔹 (F i)))
  let C := root_sum 𝔹.toSup_order f q
  have hqc (i) : 𝔹.le (q i) c := 𝔹.le_trans (hq i) (𝔹.meet_le_left _ _)
  have hqG (i) : 𝔹.le (q i) (bv_mem 𝔹 (F i) G) :=
    𝔹.le_trans (hq i) (𝔹.le_trans (𝔹.meet_le_right _ _) (mem_root 𝔹 G i))
  have hfi (i) : 𝔹.le (q i) (bv_mem 𝔹 (f i) (F i)) := by
    rw [hf i]
    exact 𝔹.imp_use (𝔹.le_trans (hqc i) (𝔹.le_trans hn (𝔹.iInf_le _ (F i)))) (hqG i)
  have hsel (i) : 𝔹.le (q i) (selects 𝔹 C (F i)) := by
    have huni (K : BV_graph.{u, u} B) :
        𝔹.le (𝔹.meet (𝔹.meet (q i) (bv_mem 𝔹 K (F i))) (bv_mem 𝔹 K C)) (bv_eq 𝔹 K (f i)) := by
      rw [sum_mem, 𝔹.meet_iSup, 𝔹.iSup_le_iff]
      intro j
      by_cases hij : i = j
      · subst j; exact 𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_right _ _)
      · let e := 𝔹.meet (𝔹.meet (q i) (bv_mem 𝔹 K (F i)))
          (𝔹.meet (q j) (bv_eq 𝔹 K (f j)))
        have hei : 𝔹.le e (q i) := 𝔹.le_trans (𝔹.meet_le_left _ _) (𝔹.meet_le_left _ _)
        have hej : 𝔹.le e (q j) := 𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_left _ _)
        have hki : 𝔹.le e (bv_mem 𝔹 K (F i)) :=
          𝔹.le_trans (𝔹.meet_le_left _ _) (𝔹.meet_le_right _ _)
        have hkj : 𝔹.le e (bv_mem 𝔹 K (F j)) := by
          have heq : 𝔹.le e (bv_eq 𝔹 (f j) K) := by
            rw [eq_symm]; exact 𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_right _ _)
          exact 𝔹.le_trans (𝔹.le_meet heq (𝔹.le_trans hej (hfi j))) (mem_left 𝔹 (f j) K (F j))
        have hab := 𝔹.imp_use (𝔹.le_trans (𝔹.le_trans hei (hqc i))
          (𝔹.le_trans hd (𝔹.iInf_le _ (F i)))) (𝔹.le_trans hei (hqG i))
        have hab' := 𝔹.imp_use (𝔹.le_trans hab (𝔹.iInf_le _ (F j))) (𝔹.le_trans hej (hqG j))
        have hneg := 𝔹.imp_use hab' (𝔹.le_trans (𝔹.le_meet hei hej) (hdis i j hij))
        have hmem := 𝔹.le_trans (𝔹.le_meet hki hkj) (𝔹.le_iSup
          (fun J : BV_graph.{u, u} B => 𝔹.meet (bv_mem 𝔹 J (F i)) (bv_mem 𝔹 J (F j))) K)
        exact 𝔹.le_trans (𝔹.imp_use hneg hmem) (𝔹.bot_le _)
    apply 𝔹.le_trans _ (𝔹.le_iSup (fun H : BV_graph.{u, u} B =>
      𝔹.meet (𝔹.meet (bv_mem 𝔹 H C) (bv_mem 𝔹 H (F i)))
        (𝔹.iInf (fun K : BV_graph.{u, u} B =>
          𝔹.imp (𝔹.meet (bv_mem 𝔹 K C) (bv_mem 𝔹 K (F i))) (bv_eq 𝔹 K H)))) (f i))
    apply 𝔹.le_meet
    · apply 𝔹.le_meet _ (hfi i)
      rw [sum_mem]
      simpa only [eq_refl, BA_alg.meet_top] using
        𝔹.le_iSup (fun j => 𝔹.meet (q j) (bv_eq 𝔹 (f i) (f j))) i
    · apply (𝔹.le_iInf_iff _ _).mpr
      intro K
      apply (𝔹.le_imp_iff _ _ _).mpr
      exact 𝔹.le_trans (𝔹.le_meet
        (𝔹.le_meet (𝔹.meet_le_left _ _) (𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_right _ _)))
        (𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_left _ _))) (huni K)
  refine ⟨C, (bounded_all 𝔹 G _ (selects_stable 𝔹 C) c).mpr (fun i => ?_)⟩
  apply 𝔹.le_trans (hcov i)
  apply (𝔹.iSup_le_iff _ _).mpr
  intro j
  rw [𝔹.meet_comm, eq_symm 𝔹 (F i) (F j)]
  exact 𝔹.le_trans (𝔹.meet_mono (𝔹.le_refl _) (hsel j)) (selects_stable 𝔹 C (F j) (F i))

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_2_Choice
