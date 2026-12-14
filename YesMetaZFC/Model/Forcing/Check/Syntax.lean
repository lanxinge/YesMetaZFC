import YesMetaZFC.Model.Forcing.Names.Realization
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 规范名称的内部递归图

部分递归图的定义域向成员封闭，且每个值恰由前驱值加上固定标签 b 构成。
规范名称由包含指定输入输出的这种集合图定义；所有证书都是地模型对象。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

noncomputable def Check_step_d (b F x t : M.Domain) : Prop :=
  (∀ y, M.mem y x → ∃ s, Entry_d M y s F) ∧
  ∀ p, M.mem p t ↔ ∃ y s, M.mem y x ∧ Entry_d M y s F ∧ KPair_d M p s b

set_predicate existing Entry_d / entry_m (x t F) in M :=
  ⟪∃ p, kpair_sat_l(p, x, t) ∧ p ∈ F⟫

set_predicate Check_step_check_d / check_step_m (b F x t) in M satisfies check_step_read_l :=
  ⟪(∀ y ∈ x, ∃ s, entry_sat_l(y, s, F)) ∧
    ∀ p, p ∈ t ↔ ∃ y ∈ x, ∃ s, entry_sat_l(y, s, F) ∧ kpair_sat_l(p, s, b)⟫

theoremₛ check_step_sat_l (hE : Extensional M) {n} (ρ : Env M n) (b F x t : Term n) :
    Formula.satisfies ρ (check_step_m b F x t) ↔
      Check_step_d M (b.eval ρ) (F.eval ρ) (x.eval ρ) (t.eval ρ) := by
  rw [check_step_read_l M hE]
  exact and_congr_right fun _ => forall_congr' fun p => iff_congr Iff.rfl
    ⟨fun ⟨y, hy, s, hs, hp⟩ => ⟨y, s, hy, hs, hp⟩,
      fun ⟨y, s, hy, hs, hp⟩ => ⟨y, hy, s, hs, hp⟩⟩

set_predicate Check_graph_d / check_graph_m (b F) in M :=
  ⟪(∀ p ∈ F, ∃ x t, kpair_sat_l(p, x, t)) ∧
    ∀ x t, entry_sat_l(x, t, F) → check_step_sat_l(b, F, x, t)⟫

set_predicate Check_d / check_m (b x t) in M :=
  ⟪∃ F, Check_graph_d(b, F) ∧ entry_sat_l(x, t, F)⟫

/-- 不先假定递归值唯一，就已能取得子对象的递归图证书。 -/
theoremₛ check_child_l {b x t} (h : Check_d M b x t) {y} (hy : M.mem y x) :
    ∃ s, Check_d M b y s := by
  obtain_dep ⟨F, hF, ht⟩ := h
  obtain ⟨s, hs⟩ := (hF.2 x t ht).1 y hy
  exact ⟨s, F, hF, hs⟩

end YesMetaZFC.Model.Forcing.Internal
