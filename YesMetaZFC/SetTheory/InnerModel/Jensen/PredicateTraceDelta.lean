import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 在传递界上消去谓词的有界公式

谓词原子用迹参数的隶属关系替换。量词所及的元素仍在同一传递界内，
所以一次替换同时适用于原层、超幂的传递像以及任意两个有相同局部谓词迹的结构。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem pr_source_closed_l {a n} {p : Formula a n} (h : (source_core_l p).FreeClosed) : p.FreeClosed := by
  induction p <;> simp only [source_core_l, Definitional.Formula.FreeClosed] at h ⊢
  case atom r _ ts =>
    have hl : (ts 0).weaken.freeSupport = [] := by cases r <;> exact h.1.2
    have hr : (ts 1).weaken.freeSupport = [] := by cases r <;> exact h.2.2
    exact Fin.cases ((Definitional.Term.freeSupport_weaken _).symm.trans hl)
      (Fin.cases ((Definitional.Term.freeSupport_weaken _).symm.trans hr) (fun i => i.elim0))
  all_goals first | exact h | exact ‹_ → _› h | exact ⟨‹_ → _› h.1, ‹_ → _› h.2⟩

private theorem pr_core_closed_l {n} {p : Formula 0 n} (h : (spred_core_l p).FreeClosed) : p.FreeClosed := by
  induction p <;> simp only [spred_core_l, Definitional.Formula.FreeClosed] at h ⊢
  case mem => exact h.1
  case atom _ h₀ _ => have h₀ : (0 : Nat) < 0 := h₀; omega
  all_goals first | exact h | exact ‹_ → _› h | exact ⟨‹_ → _› h.1, ‹_ → _› h.2⟩

/-- 译式只读取指定的参数槽和界内的谓词迹。 -/
def Pr_trace_read_d {n m} (r : Fin n → Fin m) (T : Term m) (p : Formula 1 n) (q : Formula 1 m) : Prop :=
  ∀ {c X A R B : M.Domain} (_k : M.Models KP) (hs : Spred_d I c X A R)
    (_tx : M.TransitiveSet X) (_tb : M.TransitiveSet B)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (η : Env M m),
    (∀ i, (ρ.bound i).val = η.bound (r i) ∧ M.mem (ρ.bound i).val B) →
    (∀ x, M.mem x B → (M.mem x A ↔ M.mem x (T.eval η))) →
    (Formula.satisfies ρ p ↔ Formula.satisfies η q)

theorem pr_trace_delta_l {n} {p : Formula 1 n} (dp : Pr_delta_d p) :
    p.FreeClosed → ∀ {m} (r : Fin n → Fin m) (T : Term m), T.freeSupport = [] →
      ∃ q : Formula 1 m, q.IsDelta0 ∧ q.FreeClosed ∧ Pr_trace_read_d I r T p q := by
  induction dp with
  | @pure n p d =>
    intro hc m r T ht
    have cp := pr_source_closed_l (pr_core_closed_l hc)
    refine ⟨p.rename r, d.rename_l _, (Definitional.Formula.freeClosed_rename _ _).mpr cp, ?_⟩
    intro c X A R B k hs tx _ ρ η same _
    exact (pr_base_sat_l I k hs tx ρ p d).trans
      ((Formula.closed_env_l p cp (funext fun i => (same i).1)).trans (Formula.satisfies_rename η r p).symm)
  | predicate x =>
    intro hc m r T ht
    obtain ⟨i, rfl⟩ := rt_term_l x hc.1
    refine ⟨.mem (.bound (r i)) T, .mem .., ⟨rfl, ht⟩, ?_⟩
    intro c X A R B k hs tx tb ρ η same mark
    rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff]
    exact ((spred_read_l I k hs (ρ.bound i).val (ρ.bound i).val).1).trans
      ((mark _ (same i).2).trans (by rw [(same i).1]; rfl))
  | member x y =>
    intro hc m r T ht
    obtain ⟨i, rfl⟩ := rt_term_l x hc.1.1
    obtain ⟨j, rfl⟩ := rt_term_l y hc.1.2
    refine ⟨.mem (.bound (r i)) (.bound (r j)), .mem .., ⟨rfl, rfl⟩, ?_⟩
    intro c X A R B k hs tx tb ρ η same mark
    rw [pr_mem_sat_l I k hs, Formula.satisfies_mem_iff]
    change M.mem (ρ.bound i).val (ρ.bound j).val ↔ M.mem (η.bound (r i)) (η.bound (r j))
    rw [(same i).1, (same j).1]
  | neg dp ih =>
    intro hc m r T ht
    obtain ⟨q, dq, cq, sat⟩ := ih hc r T ht
    refine ⟨.neg q, .neg dq, cq, ?_⟩
    intro c X A R B k hs tx tb ρ η same mark
    simpa only [Formula.satisfies_neg_iff] using not_congr (sat k hs tx tb ρ η same mark)
  | conj dp ep ih jh | disj dp ep ih jh | imp dp ep ih jh | iff dp ep ih jh =>
    intro hc m r T ht
    obtain ⟨q, dq, cq, sq⟩ := ih hc.1 r T ht
    obtain ⟨s, ds, cs, ss⟩ := jh hc.2 r T ht
    first
    | exact ⟨.conj q s, .conj dq ds, ⟨cq, cs⟩, fun k hs tx tb ρ η same mark => by
        simpa only [Formula.satisfies_conj_iff] using and_congr (sq k hs tx tb ρ η same mark) (ss k hs tx tb ρ η same mark)⟩
    | exact ⟨.disj q s, .disj dq ds, ⟨cq, cs⟩, fun k hs tx tb ρ η same mark => by
        simpa only [Formula.satisfies_disj_iff] using or_congr (sq k hs tx tb ρ η same mark) (ss k hs tx tb ρ η same mark)⟩
    | exact ⟨.imp q s, .imp dq ds, ⟨cq, cs⟩, fun k hs tx tb ρ η same mark => by
        simpa only [Formula.satisfies_imp_iff] using imp_congr (sq k hs tx tb ρ η same mark) (ss k hs tx tb ρ η same mark)⟩
    | exact ⟨.iff q s, .iff dq ds, ⟨cq, cs⟩, fun k hs tx tb ρ η same mark => by
        simpa only [Formula.satisfies_iff_iff] using iff_congr (sq k hs tx tb ρ η same mark) (ss k hs tx tb ρ η same mark)⟩
  | all s dp ih =>
    intro hc m r T ht
    obtain ⟨i, rfl⟩ := rt_term_l s ((Definitional.Term.freeSupport_weaken s).symm.trans hc.1.1.2)
    obtain ⟨q, dq, cq, sat⟩ := ih hc.2 (Fin.cases 0 (fun j => (r j).succ)) T.weaken
      ((Definitional.Term.freeSupport_weaken T).trans ht)
    refine ⟨Formula.forallMem (.bound (r i)) q, .forallMem _ dq, ⟨⟨rfl, rfl⟩, cq⟩, ?_⟩
    intro c X A R B k hs tx tb ρ η same mark
    rw [pr_all_sat_l I k hs, Formula.satisfies_forallMem_iff]
    have root (y : M.Domain) (hy : M.mem y (ρ.bound i).val) : M.mem y X := tx _ (ρ.bound i).property y hy
    have body y (hy : M.mem y (ρ.bound i).val) := sat k hs tx tb (ρ.push ⟨y, root y hy⟩) (η.push y)
      (Fin.cases ⟨rfl, tb _ (same i).2 y hy⟩ same) (by simpa only [Definitional.Term.eval_weaken] using mark)
    have mem y : M.mem y (ρ.bound i).val ↔ M.mem y (η.bound (r i)) := by rw [(same i).1]
    refine ⟨fun h y hy => ?_, fun h y hy => (body y.val hy).mpr (h y.val ((mem y.val).mp hy))⟩
    have hy' := (mem y).mpr hy
    exact (body y hy').mp (h ⟨y, root y hy'⟩ hy')
  | some s dp ih =>
    intro hc m r T ht
    obtain ⟨i, rfl⟩ := rt_term_l s ((Definitional.Term.freeSupport_weaken s).symm.trans hc.1.1.2)
    obtain ⟨q, dq, cq, sat⟩ := ih hc.2 (Fin.cases 0 (fun j => (r j).succ)) T.weaken
      ((Definitional.Term.freeSupport_weaken T).trans ht)
    refine ⟨Formula.existsMem (.bound (r i)) q, .existsMem _ dq, ⟨⟨rfl, rfl⟩, cq⟩, ?_⟩
    intro c X A R B k hs tx tb ρ η same mark
    simp only [pr_some_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      pr_mem_sat_l I k hs, Definitional.Term.eval_newest, Definitional.Term.eval_weaken,
      Formula.satisfies_existsMem_iff]
    have root (y : M.Domain) (hy : M.mem y (ρ.bound i).val) : M.mem y X := tx _ (ρ.bound i).property y hy
    have body y (hy : M.mem y (ρ.bound i).val) := sat k hs tx tb (ρ.push ⟨y, root y hy⟩) (η.push y)
      (Fin.cases ⟨rfl, tb _ (same i).2 y hy⟩ same) (by simpa only [Definitional.Term.eval_weaken] using mark)
    have mem y : M.mem y (ρ.bound i).val ↔ M.mem y (η.bound (r i)) := by rw [(same i).1]
    refine ⟨fun ⟨y, hy, hq⟩ => ⟨y.val, (mem y.val).mp hy, (body y.val hy).mp hq⟩, ?_⟩
    rintro ⟨y, hy, hq⟩
    have hy' := (mem y).mpr hy
    exact ⟨⟨y, root y hy'⟩, hy', (body y hy').mpr hq⟩

end YesMetaZFC.SetTheory.InnerModel
