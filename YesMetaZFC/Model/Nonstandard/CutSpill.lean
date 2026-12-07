import YesMetaZFC.Tactic.ObtainDep
/-! # 截面两侧的强溢流与欠留

上行只取「到指定上界之前再无见证」的极小点，下行只取指定下界以上的首个见证。
这两个局部最小元条件由各模型分别验证。
-/
namespace YesMetaZFC.Model.Nonstandard.Cut
set_option autoImplicit false
universe u
variable {A : Type u} {r : A → A → Prop} {I P Q : A → Prop}

/-- 在截面内任意靠上处仍有满足 P 的点。 -/
noncomputable def Cof_d (r : A → A → Prop) (I P : A → Prop) : Prop :=
  ∀ a, I a → ∃ b, I b ∧ r a b ∧ P b

/-- 在截面外任意靠下处仍有满足 P 的点。 -/
noncomputable def Coi_d (r : A → A → Prop) (I P : A → Prop) : Prop :=
  ∀ b, ¬ I b → ∃ a, ¬ I a ∧ r a b ∧ P a

/-- 只要求指定谓词在非空时取极小点。 -/
noncomputable def Min_d (r : A → A → Prop) (P : A → Prop) : Prop :=
  (∃ a, P a) → ∃ a, P a ∧ ∀ b, r b a → ¬ P b

theorem Min_d.congr_l (h : Min_d r P) (e : ∀ a, P a ↔ Q a) : Min_d r Q := by
  rintro ⟨b, hb⟩
  obtain_dep ⟨a, ha, hm⟩ := h ⟨b, (e b).mpr hb⟩
  exact ⟨a, (e a).mp ha, fun b hba hb => hm b hba ((e b).mpr hb)⟩

/-- 若 b 下方没有截面外的 P 点，则「到 b 之前再无 P 点」恰好定义截面外侧。 -/
theorem overspill_l (cross : ∀ ⦃a b⦄, I a → ¬ I b → r a b)
    (down : ∀ ⦃a b⦄, r a b → I b → I a)
    (prev : ∀ b, ¬ I b → ∃ a, ¬ I a ∧ r a b)
    (min : ∀ b, ¬ I b → Min_d r (fun a => ∀ x, r a x → r x b → ¬ P x))
    (h : Cof_d r I P) : Coi_d r I P := by
  intro b hb
  apply Classical.byContradiction
  intro no
  have stop (a : A) (ha : ¬ I a) : ∀ x, r a x → r x b → ¬ P x :=
    fun x hax hxb hx => no ⟨x, fun hi => ha (down hax hi), hxb, hx⟩
  obtain_dep ⟨a, ha, hm⟩ := min b hb ⟨b, stop b hb⟩
  have na : ¬ I a := by
    intro ia
    obtain_dep ⟨x, ix, hax, hx⟩ := h a ia
    exact ha x hax (cross ix hb) hx
  obtain_dep ⟨x, nx, hxa⟩ := prev a na
  exact hm x hxa (stop x nx)

/-- 取 a 上方首个 P 点。若它在截面外，共初性便给出更小的 P 点。 -/
theorem underspill_l (cross : ∀ ⦃a b⦄, I a → ¬ I b → r a b) (proper : ∃ b, ¬ I b)
    (min : ∀ a, I a → Min_d r (fun b => r a b ∧ P b))
    (h : Coi_d r I P) : Cof_d r I P := by
  intro a ha
  obtain ⟨b, nb⟩ := proper
  obtain_dep ⟨x, nx, _, hx⟩ := h b nb
  obtain_dep ⟨y, hy, hm⟩ := min a ha ⟨x, cross ha nx, hx⟩
  refine ⟨y, Classical.byContradiction (fun ny => ?_), hy⟩
  obtain_dep ⟨z, nz, hzy, hz⟩ := h y ny
  exact hm z hzy ⟨cross ha nz, hz⟩

/-- 若 P 包含整条截面，则对 ¬P 应用欠留可得延入截面外的初段。 -/
theorem initial_l (spill : Coi_d r I (fun x => ¬ P x) → Cof_d r I (fun x => ¬ P x))
    (nonempty : ∃ a, I a) (h : ∀ a, I a → P a) : ∃ b, ¬ I b ∧ ∀ a, r a b → P a := by
  apply Classical.byContradiction
  intro no
  have d : Coi_d r I (fun x => ¬ P x) := by
    intro b hb
    apply Classical.byContradiction
    intro nb
    exact no ⟨b, hb, fun a hab => Classical.byContradiction
      (fun na => nb ⟨a, fun ia => na (h a ia), hab, na⟩)⟩
  obtain ⟨a, ha⟩ := nonempty
  obtain_dep ⟨b, hb, _, nb⟩ := spill d a ha
  exact nb (h b hb)

/-- 若 P 包含截面外侧，则对 ¬P 应用强溢流可得从截面内开始的尾段。 -/
theorem final_l (spill : Cof_d r I (fun x => ¬ P x) → Coi_d r I (fun x => ¬ P x))
    (proper : ∃ b, ¬ I b) (h : ∀ b, ¬ I b → P b) : ∃ a, I a ∧ ∀ b, r a b → P b := by
  apply Classical.byContradiction
  intro no
  have d : Cof_d r I (fun x => ¬ P x) := by
    intro a ha
    apply Classical.byContradiction
    intro na
    exact no ⟨a, ha, fun b hab => Classical.byContradiction
      (fun nb => na ⟨b, Classical.byContradiction (fun ib => nb (h b ib)), hab, nb⟩)⟩
  obtain ⟨b, hb⟩ := proper
  obtain_dep ⟨a, ha, _, na⟩ := spill d b hb
  exact na (h a ha)

end YesMetaZFC.Model.Nonstandard.Cut
