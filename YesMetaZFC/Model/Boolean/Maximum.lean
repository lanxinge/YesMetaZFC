import YesMetaZFC.Model.Boolean.Algebra
import YesMetaZFC.Model.Boolean.ChainFixedPoint
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Boolean.Equality

section _merged_0_Refinement
/-! # 完备布尔代数中的不交细化

对尚未覆盖的布尔部分选一个非零增量，以链不动点取到完整覆盖。
生成链的各个增量两两不交；选择只出现在存在性证明内部。
-/

namespace YesMetaZFC.Model.Boolean
universe u
namespace CB_alg
variable {B : Type u} (𝔹 : CB_alg B)

/-- 任意布尔族都有保持上确界的不交细化，指标仍是原布尔值域的子集。 -/
theorem disjoint_refinement (p : B → Prop) :
    ∃ q : B → Prop,
      (∀ b, q b → b ≠ 𝔹.bot ∧ ∃ c, p c ∧ 𝔹.le b c) ∧
      (∀ b c, q b → q c → b ≠ c → 𝔹.meet b c = 𝔹.bot) ∧
      𝔹.sup q = 𝔹.sup p := by
  classical
  have step (b : B) : ∃ c, 𝔹.le c (𝔹.neg b) ∧
      (c = 𝔹.bot ∨ ∃ d, p d ∧ 𝔹.le c d) ∧ (c = 𝔹.bot → 𝔹.le (𝔹.sup p) b) := by
    by_cases h : 𝔹.le (𝔹.sup p) b
    · exact ⟨𝔹.bot, 𝔹.bot_le _, Or.inl rfl, fun _ => h⟩
    · have hex : ∃ d, p d ∧ ¬ 𝔹.le d b := by
        apply Classical.byContradiction
        intro k
        apply h
        apply (𝔹.sup_le_iff p b).mpr
        intro d hd
        apply Classical.byContradiction
        exact fun hn => k ⟨d, hd, hn⟩
      obtain_dep ⟨d, hd, hn⟩ := hex
      refine ⟨𝔹.meet d (𝔹.neg b), 𝔹.meet_le_right _ _,
        Or.inr ⟨d, hd, 𝔹.meet_le_left _ _⟩, fun hz => ?_⟩
      apply False.elim
      apply hn
      apply (𝔹.le_iff_meet_neg d b).mpr
      rw [hz]
      exact 𝔹.le_refl _
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice step
  let R := 𝔹.toCS
  let f (b : B) := 𝔹.join b (g b)
  have hf (b : B) : R.le b (f b) := 𝔹.le_join_left _ _
  let q (c : B) := c ≠ 𝔹.bot ∧ ∃ b, FP_stage R f b ∧ c = g b
  have hq (c : B) (hc : q c) : c ≠ 𝔹.bot ∧ ∃ d, p d ∧ 𝔹.le c d := by
    obtain_dep ⟨hne, b, _, rfl⟩ := hc
    rcases (hg b).2.1 with h | h
    · exact False.elim (hne h)
    · exact ⟨hne, h⟩
  refine ⟨q, hq, ?_, ?_⟩
  · intro c d hc hd hne
    obtain_dep ⟨_, b, hb, rfl⟩ := hc
    obtain_dep ⟨_, a, ha, rfl⟩ := hd
    have hba : b ≠ a := fun h => hne (congrArg g h)
    rcases R.stage_chain f hf b a hb ha with h | h
    · exact 𝔹.meet_eq_bot_of_bounds
        (𝔹.le_trans (𝔹.le_join_right _ _) (R.stage_extreme f hf ha b hb h hba)) (hg a).1
    · rw [𝔹.meet_comm]
      exact 𝔹.meet_eq_bot_of_bounds
        (𝔹.le_trans (𝔹.le_join_right _ _) (R.stage_extreme f hf hb a ha h (Ne.symm hba))) (hg b).1
  · apply 𝔹.le_antisymm
    · apply (𝔹.sup_le_iff _ _).mpr
      intro c hc
      obtain_dep ⟨d, hd, hcd⟩ := (hq c hc).2
      exact 𝔹.le_trans hcd (𝔹.le_sup hd)
    · have hgq (b : B) (hb : FP_stage R f b) : 𝔹.le (g b) (𝔹.sup q) := by
        by_cases h : g b = 𝔹.bot
        · rw [h]; exact 𝔹.bot_le _
        · exact 𝔹.le_sup ⟨h, b, hb, rfl⟩
      have hstage (b : B) (hb : FP_stage R f b) : 𝔹.le b (𝔹.sup q) := by
        induction hb with
        | bot => exact 𝔹.bot_le _
        | @step b hb ih => exact (𝔹.join_le_iff _ _ _).mpr ⟨ih, hgq b hb⟩
        | sup p hp hc ih => exact R.sup_le p hc _ ih
      obtain_dep ⟨b, hb, hfb, _⟩ := R.stage_max f hf
      have hgb : 𝔹.le (g b) b := by
        have h : 𝔹.le (g b) (f b) := 𝔹.le_join_right _ _
        rwa [hfb] at h
      have hz : g b = 𝔹.bot := by
        apply 𝔹.le_antisymm _ (𝔹.bot_le _)
        have h := 𝔹.le_meet hgb (hg b).1
        simpa only [𝔹.meet_neg] using h
      exact 𝔹.le_trans ((hg b).2.2 hz) (hstage b hb)

end CB_alg
end YesMetaZFC.Model.Boolean
end _merged_0_Refinement

section _merged_1_RootSum
/-! # 带权小图族的有根并合

复用原小图并合的节点、边与良基性。标签中的类型相等由命题指标的上确界处理，
构造不要求小指标域可判等，也不选择商代表。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u v w
variable {B : Type v} {ι : Type u}

noncomputable def sum_val (R : Sup_order B) (F : ι → BV_graph.{u, v} B) (w : ι → B) :
    Option (Σ i, (F i).Domain) → Option (Σ i, (F i).Domain) → B
  | some ⟨i, a⟩, none => R.iSup (fun _ : a = (F i).root => w i)
  | some ⟨i, a⟩, some ⟨j, b⟩ => R.iSup (fun h : i = j => (F j).val (h ▸ a) b)
  | none, _ => R.bot

noncomputable def root_sum (R : Sup_order B) (F : ι → BV_graph.{u, v} B) (w : ι → B) : BV_graph.{u, v} B where
  toWF_graph := SmallGraph.WF_graph.root_sum (fun i => (F i).toWF_graph)
  val := sum_val R F w

@[simp] theorem sum_val_root (R : Sup_order B) (F : ι → BV_graph.{u, v} B) (w : ι → B) (i : ι) :
    (root_sum R F w).val (some ⟨i, (F i).root⟩) none = w i := R.iSup_proof rfl _

@[simp] theorem sum_val_step (R : Sup_order B) (F : ι → BV_graph.{u, v} B) (w : ι → B)
    (i : ι) (a b : (F i).Domain) :
    (root_sum R F w).val (some ⟨i, a⟩) (some ⟨i, b⟩) = (F i).val a b := R.iSup_proof rfl _

variable (𝔹 : CB_alg B)

theorem sum_at_eq (F : ι → BV_graph.{u, v} B) (w : ι → B) (i : ι) (a : (F i).Domain) :
    bv_eq 𝔹 ((F i).at_node a) ((root_sum 𝔹.toSup_order F w).at_node (some ⟨i, a⟩)) = 𝔹.top := by
  apply eq_of_map 𝔹 _ _ (fun b => some ⟨i, b⟩) rfl
  · intro b c h; exact SmallGraph.SG_graph.Sum_edge.step i h
  · intro b c _; exact sum_val_step 𝔹.toSup_order F w i b c
  · intro b c h
    obtain_dep ⟨a, ha, hc⟩ := SmallGraph.SG_graph.sum_step (fun i => (F i).toSG_graph) h
    exact ⟨a, ha, hc.symm⟩

/-- 并合根的隶属值恰好是各分量名称的带权上确界。 -/
theorem sum_mem (F : ι → BV_graph.{u, v} B) (w : ι → B) (G : BV_graph.{w, v} B) :
    bv_mem 𝔹 G (root_sum 𝔹.toSup_order F w) =
      𝔹.iSup (fun i => 𝔹.meet (w i) (bv_eq 𝔹 G (F i))) := by
  apply 𝔹.le_antisymm
  · apply (𝔹.iSup_le_iff _ _).mpr
    rintro ⟨b, hb⟩
    change SmallGraph.SG_graph.Sum_edge (fun i => (F i).toSG_graph) b none at hb
    cases hb with
    | root i =>
        change 𝔹.le (𝔹.meet ((root_sum 𝔹.toSup_order F w).val (some ⟨i, (F i).root⟩) none)
          (bv_eq 𝔹 G ((root_sum 𝔹.toSup_order F w).at_node (some ⟨i, (F i).root⟩)))) _
        rw [sum_val_root, ← eq_congr_right 𝔹 G (F i) _ (sum_at_eq 𝔹 F w i (F i).root)]
        exact 𝔹.le_iSup (fun i => 𝔹.meet (w i) (bv_eq 𝔹 G (F i))) i
  · apply (𝔹.iSup_le_iff _ _).mpr
    intro i
    have h := mem_intro 𝔹 G (root_sum 𝔹.toSup_order F w)
      ⟨some ⟨i, (F i).root⟩, SmallGraph.SG_graph.Sum_edge.root i⟩
    change 𝔹.le (𝔹.meet ((root_sum 𝔹.toSup_order F w).val (some ⟨i, (F i).root⟩) none)
      (bv_eq 𝔹 G ((root_sum 𝔹.toSup_order F w).at_node (some ⟨i, (F i).root⟩)))) _ at h
    rwa [sum_val_root, ← eq_congr_right 𝔹 G (F i) _ (sum_at_eq 𝔹 F w i (F i).root)] at h

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_1_RootSum

section _merged_2_Mixing
/-! # 布尔名称的混合

把各分量的根成员按混合系数重新加权后并合；整个构造继续使用小节点域。
不交系数下，混合名称在每个系数所控制的部分与相应分量等同。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u v x
variable {B : Type v} (𝔹 : CB_alg B) {ι : Type u}

noncomputable def mix (F : ι → BV_graph.{u, v} B) (w : ι → B) : BV_graph.{u, v} B :=
  root_sum 𝔹.toSup_order
    (fun a : Σ i, (F i).Child (F i).root => (F a.1).at_node a.2)
    (fun a => 𝔹.meet (w a.1) ((F a.1).val a.2 (F a.1).root))

theorem mix_mem (F : ι → BV_graph.{u, v} B) (w : ι → B) (G : BV_graph.{x, v} B) :
    bv_mem 𝔹 G (mix 𝔹 F w) = 𝔹.iSup (fun i => 𝔹.meet (w i) (bv_mem 𝔹 G (F i))) := by
  rw [mix, sum_mem]
  simp only [BA_alg.meet_assoc]
  rw [𝔹.iSup_sigma (fun i (a : (F i).Child (F i).root) =>
    𝔹.meet (w i) (𝔹.meet ((F i).val a (F i).root) (bv_eq 𝔹 G ((F i).at_node a))))]
  apply congrArg 𝔹.iSup
  funext i
  exact (𝔹.meet_iSup (w i) (fun a : (F i).Child (F i).root =>
    𝔹.meet ((F i).val a (F i).root) (bv_eq 𝔹 G ((F i).at_node a)))).symm

theorem mix_eq (F : ι → BV_graph.{u, v} B) (w : ι → B)
    (hd : ∀ i j, i ≠ j → 𝔹.meet (w i) (w j) = 𝔹.bot) (i : ι) :
    𝔹.le (w i) (bv_eq 𝔹 (mix 𝔹 F w) (F i)) := by
  classical
  apply le_eq_of_mem 𝔹 (mix 𝔹 F w) (F i) (w i)
  · intro G
    rw [mix_mem, 𝔹.meet_iSup]
    apply (𝔹.iSup_le_iff _ _).mpr
    intro j
    by_cases h : j = i
    · subst j
      exact 𝔹.le_trans (𝔹.meet_le_right _ _) (𝔹.meet_le_right _ _)
    · rw [← 𝔹.meet_assoc, hd i j (Ne.symm h), 𝔹.bot_meet]
      exact 𝔹.bot_le _
  · intro G
    rw [mix_mem]
    exact 𝔹.le_iSup (fun j => 𝔹.meet (w j) (bv_mem 𝔹 G (F j))) i

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_2_Mixing

section _merged_3_Maximum
/-! # 标准布尔宇宙的最大值原理

先按可取的布尔值作不交细化，再给每个细化系数选择一个名称见证并混合。
布尔值域是小类型，名称载体始终固定在 `Type (u+1)`。
-/

namespace YesMetaZFC.Model.Boolean.BV_graph
universe u
variable {B : Type u} (𝔹 : CB_alg B)

/-- 尊重布尔值等号的谓词，其存在量词值由一个实际名称取得。 -/
theorem maximum (p : BV_graph.{u, u} B → B)
    (h : ∀ G H, 𝔹.le (𝔹.meet (bv_eq 𝔹 G H) (p G)) (p H)) :
    ∃ G, p G = 𝔹.iSup p := by
  obtain_dep ⟨q, hq, hd, hs⟩ := 𝔹.disjoint_refinement (fun b => ∃ G, p G = b)
  let I := {b : B // q b}
  have hw (i : I) : ∃ G, 𝔹.le i.1 (p G) := by
    obtain_dep ⟨b, ⟨G, rfl⟩, hb⟩ := (hq i.1 i.2).2
    exact ⟨G, hb⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice hw
  let w (i : I) := i.1
  have hd' (i j : I) (hne : i ≠ j) : 𝔹.meet (w i) (w j) = 𝔹.bot :=
    hd i.1 j.1 i.2 j.2 (fun he => hne (Subtype.ext he))
  refine ⟨mix 𝔹 F w, 𝔹.le_antisymm (𝔹.le_iSup p (mix 𝔹 F w)) ?_⟩
  change 𝔹.le (𝔹.sup (fun b => ∃ G, p G = b)) _
  rw [← hs]
  apply (𝔹.sup_le_iff _ _).mpr
  intro b hb
  let i : I := ⟨b, hb⟩
  have he : 𝔹.le b (bv_eq 𝔹 (F i) (mix 𝔹 F w)) := by
    rw [eq_symm]
    exact mix_eq 𝔹 F w hd' i
  exact 𝔹.le_trans (𝔹.le_meet he (hF i)) (h (F i) (mix 𝔹 F w))

end YesMetaZFC.Model.Boolean.BV_graph
end _merged_3_Maximum
