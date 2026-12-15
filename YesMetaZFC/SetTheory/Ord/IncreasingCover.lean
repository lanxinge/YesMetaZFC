import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.Tactic.Witness.Let

/-! # 递增集合列对内部有限参数列的统一覆盖

阶段列是实际集合函数。用它和参数列作分离参数，在模型内部 ω 上归纳，
逐次合并两个阶段界；结论包含外部非标准的有限长度，不使用选择公理。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ increasing_finite_cover_l (hZF : M.Models ZF) {ω V F Z k s}
    (hw : M.IsOmega ω) (stages : Fn0_d ω V F)
    (cover : ∀ x, M.mem x Z → ∃ n, M.mem n ω ∧ ∃ Y, Rd_entry_d n Y F ∧ M.mem x Y)
    (mono : ∀ n m Y T, M.mem n ω → M.mem m ω → M.MemberSubset n m →
      Rd_entry_d n Y F → Rd_entry_d m T F → M.MemberSubset Y T)
    (hk : M.mem k ω) (seq : Fn0_d k Z s) :
    ∃ n, M.mem n ω ∧ ∃ Y, Rd_entry_d n Y F ∧
      ∀ i x, M.mem i k → Rd_entry_d i x s → M.mem x Y := by
  classical
  let kp := ZF.modelsKP hZF
  let ow := hw.isOrdinal kp
  have all : ∀ n, M.mem n ω → ∃ m, M.mem m ω ∧ ∃ Y, Rd_entry_d m Y F ∧
      ∀ i, M.mem i n → ∀ x, Rd_entry_d i x s → M.mem x Y := by
    apply hw.induction
    · letₛ D := ⟪n ∈ ω | ∃ m ∈ ω, ∃ Y, rd_entry0_sat_l(m, Y, F) ∧
        ∀ i ∈ n, ∀ x, rd_entry0_sat_l(i, x, s) → x ∈ Y⟫
      exact ⟨D, hD⟩
    · intro z empty
      obtain_dep ⟨o, _, ho⟩ := hw.1.1
      obtain_dep ⟨Y, _, oy⟩ := stages.2.1 o ho
      exact ⟨o, ho, Y, oy, fun i hi _ _ => (empty i hi).elim⟩
    · intro n _ ih t succ
      obtain_dep ⟨m, hm, Y, my, bound⟩ := ih
      by_cases active : M.mem n k
      · obtain_dep ⟨x, hx, nx⟩ := seq.2.1 n active
        obtain_dep ⟨q, hq, T, qt, xt⟩ := cover x hx
        obtain_dep ⟨a, ha, ma, qa⟩ : ∃ a, M.mem a ω ∧ M.MemberSubset m a ∧ M.MemberSubset q a :=
          match ow.compare_eq_l hZF.1 hm hq with
          | .inl eq => ⟨q, hq, fun _ h => eq ▸ h, fun _ h => h⟩
          | .inr (.inl mq) => ⟨q, hq, (hw.members_areOrdinals kp q hq).transitive m mq, fun _ h => h⟩
          | .inr (.inr qm) => ⟨m, hm, fun _ h => h, (hw.members_areOrdinals kp m hm).transitive q qm⟩
        obtain_dep ⟨U, _, au⟩ := stages.2.1 a ha
        have yu := mono m a Y U hm ha ma my au
        have tu := mono q a T U hq ha qa qt au
        refine ⟨a, ha, U, au, fun i hi v iv => ?_⟩
        rcases (succ i).mp hi with hi | eq
        · exact yu v (bound i hi v iv)
        · have eq := hZF.1.eq_of_same_members i n eq
          subst i
          exact seq.2.2 n active x hx v (seq.bound_l iv).2 nx iv ▸ tu x xt
      · refine ⟨m, hm, Y, my, fun i hi x ix => ?_⟩
        rcases (succ i).mp hi with hi | eq
        · exact bound i hi x ix
        · exact (active (hZF.1.eq_of_same_members i n eq ▸ (seq.bound_l ix).1)).elim
  obtain_dep ⟨n, hn, Y, ny, bound⟩ := all k hk
  exact ⟨n, hn, Y, ny, fun i x hi => bound i hi x⟩

end YesMetaZFC.SetTheory
