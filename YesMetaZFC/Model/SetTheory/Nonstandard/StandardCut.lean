import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral

/-! # 模型自然数的标准初段

标准性量化宿主 Nat。KP 中给定内部 ω 后，用外部成员可达性逐点刻画标准初段。
-/
namespace YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

noncomputable def Std_d (x : M.Domain) : Prop := ∃ k, Num_d k x

noncomputable def Omega_std_d (ω : M.Domain) : Prop := ∀ x, M.mem x ω → Std_d x

/-- ω 的成员都是空集或另一个内部自然数的后继。 -/
theorem omega_cases_l (K : M.Models KP) {ω x : M.Domain} (hw : M.IsOmega ω)
    (hx : M.mem x ω) : (∀ y, ¬ M.mem y x) ∨ ∃ y, M.mem y ω ∧ M.SuccessorOf x y := by
  rcases (hw.members_areOrdinals K x hx).classify K.1 with h | ⟨y, _, h⟩ | h
  · exact Or.inl h
  · exact Or.inr ⟨y, hw.transitive K x hx y h.predecessor_mem, h⟩
  · exact (KP.mem_irrefl_d K x (hw.subset_limitOrdinal K h x hx)).elim

/-- 与已指定的零比较时，空集分支可直接给出等式。 -/
theorem omega_cases_eq_l (K : M.Models KP) {ω z x : M.Domain} (hw : M.IsOmega ω)
    (hz : ∀ y, ¬ M.mem y z) (hx : M.mem x ω) :
    x = z ∨ ∃ y, M.mem y ω ∧ M.SuccessorOf x y := by
  exact (omega_cases_l K hw hx).imp_left
    (fun h => K.1.eq_of_same_members x z (fun y => iff_of_false (h y) (hz y)))

theorem Std_d.down_l (hE : Extensional M) {x y : M.Domain}
    (hy : Std_d y) (hx : M.mem x y) : Std_d x := by
  obtain ⟨_, hy⟩ := hy
  obtain ⟨i, hi⟩ := (num_members_l hE hy).mp hx
  exact ⟨i.val, hi⟩

theorem std_succ_iff_l (hE : Extensional M) {x y : M.Domain}
    (hs : M.SuccessorOf y x) : Std_d y ↔ Std_d x :=
  ⟨fun hy => hy.down_l hE hs.predecessor_mem, fun ⟨k, hk⟩ => ⟨k + 1, x, hk, hs⟩⟩

/-- 非标准自然数严格大于标准初段的每一点。 -/
theorem ns_above_l (K : M.Models KP) {ω x y : M.Domain} (hw : M.IsOmega ω)
    (hx : M.mem x ω) (hn : ¬ Std_d x) (hy : Std_d y) : M.mem y x := by
  obtain ⟨k, hk⟩ := hy
  rcases (hw.membershipWellOrder K).linear.compare y (num_mem_l K.1 hw hk) x hx with h | h | h
  · exact (hn ⟨k, K.1.eq_of_same_members y x h ▸ hk⟩).elim
  · exact h
  · exact (hn (Std_d.down_l K.1 ⟨k, hk⟩ h)).elim

/-- 包含所有标准数码的内部集合必含非标准点，否则它本身已经归纳。 -/
theorem std_overspill_l (hE : Extensional M) {ω s : M.Domain} (hw : M.IsOmega ω)
    (hn : ¬ Omega_std_d ω) (h : ∀ x, Std_d x → M.mem x s) :
    ∃ x, M.mem x s ∧ ¬ Std_d x := by
  apply Classical.byContradiction
  intro n
  have std (x : M.Domain) (hx : M.mem x s) : Std_d x :=
    Classical.byContradiction (fun hs => n ⟨x, hx, hs⟩)
  have ind : M.IsInductive s := by
    obtain_dep ⟨z, hz, _⟩ := hw.1.1
    refine ⟨⟨z, hz, h z ⟨0, hz⟩⟩, ?_⟩
    intro x hx
    obtain ⟨k, hk⟩ := std x hx
    obtain_dep ⟨y, hy, _⟩ := hw.1.2 x (num_mem_l hE hw hk)
    exact ⟨y, hy, h y ⟨k + 1, x, hk, hy⟩⟩
  exact hn (fun x hx => std x (hw.2 s ind x hx))

/-- 每个标准数码对外部成员关系可达，连外延性也无需假设。 -/
theorem num_acc_l {k : Nat} {x : M.Domain} (h : Num_d k x) : Acc M.mem x := by
  induction k generalizing x with
  | zero => exact .intro x (fun y hy => (h y hy).elim)
  | succ k ih =>
    obtain_dep ⟨a, ha, hs⟩ := h
    have ac := ih ha
    refine .intro x (fun y hy => ?_)
    rcases (hs y).mp hy with hy | e
    · exact ac.inv hy
    · exact .intro y (fun z hz => ac.inv ((e z).mp hz))

/-- 从外部可达性读取实际标准数码。 -/
theorem std_of_acc_l (K : M.Models KP) {ω x : M.Domain} (hw : M.IsOmega ω)
    (h : Acc M.mem x) : M.mem x ω → Std_d x := by
  induction h with
  | intro x _ ih =>
    intro hx
    rcases omega_cases_l K hw hx with h | ⟨y, hy, hs⟩
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih y hs.predecessor_mem hy
      exact ⟨k + 1, y, hk, hs⟩

theorem std_acc_iff_l (K : M.Models KP) {ω x : M.Domain} (hw : M.IsOmega ω)
    (hx : M.mem x ω) : Acc M.mem x ↔ Std_d x :=
  ⟨fun h => std_of_acc_l K hw h hx, fun ⟨_, h⟩ => num_acc_l h⟩

/-- 整个内部 ω 标准，恰好等价于 ω 自身在外部可达。 -/
theorem std_omega_acc_iff_l (K : M.Models KP) {ω : M.Domain} (hw : M.IsOmega ω) :
    Acc M.mem ω ↔ Omega_std_d ω :=
  ⟨fun h _ hx => (std_acc_iff_l K hw hx).mp (h.inv hx),
    fun h => .intro ω (fun x hx => (std_acc_iff_l K hw hx).mpr (h x hx))⟩

end YesMetaZFC.SetTheory.Internal
