import YesMetaZFC.Model.SetTheory.Supertasks.UrnTree
import YesMetaZFC.Model.SetTheory.Supertasks.WitnessBound

/-! # 罐子清空的期限判据与树的无限枝 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn

theoremₛ allowed_closed_l (T : Tree) : Closed_l (Allowed_l T) := by
  intro r h
  let c i := r i ≤ i
  have same {n d} (e : Agree_l n (take_l d) r) : ∀ i, i < n → (d i ↔ c i) :=
    fun i v => (switch_recovers_l d i).trans (by rw [e i v])
  refine ⟨c,(permit_iff_l _ _).mpr ?_,?_⟩
  · intro k
    obtain ⟨_,⟨d,ok,rfl⟩,e⟩ := h k
    exact prefix_agree_l (same e) ((permit_iff_l T d).mp ok k)
  · funext i
    obtain ⟨_,⟨d,_,rfl⟩,e⟩ := h (i+1)
    exact (e i (Nat.lt_succ_self _)).symm.trans (take_agree_l (same e) i (Nat.lt_succ_self _))

theoremₛ allowed_compact_l (T : Tree) : Compact_l (Allowed_l T) :=
  (allowed_closed_l T).compact_l (fun i => 10*(i+1)) (fun _ h => h.legal_l.2)

theoremₛ surj_iff_empty_l (r : Plan) : Function.Surjective r ↔ ∀ x, ¬ Left_l r x := by
  refine ⟨fun h x v => ?_,fun p x => ?_⟩
  · obtain ⟨i,e⟩ := h x
    exact v i e
  · exact Classical.byContradiction fun miss => p x (fun i e => miss ⟨i,e⟩)

defₛ ClearsBy_l (T : Tree) (b : Plan) : Prop :=
  Deadlines_l (Allowed_l T) (fun i j x => x j = i) b

theoremₛ bound_iff_branch_l (T : Tree) :
    (∃ b, ClearsBy_l T b) ↔ ∃ x, Branch_l T x := by
  refine (surjection_iff_l (allowed_compact_l T)).symm.trans (Iff.trans ?_ (clear_iff_branch_l T))
  exact exists_congr fun r => and_congr_right fun _ => surj_iff_empty_l r

/-- 任意长的有限问题只需 n+2 步。统一的逐球期限可行，当且仅当树有枝。 -/
theoremₛ horizon_l (T : Tree) :
    (∀ n, ∃ r, Allowed_l T r ∧ ∀ x, x < n → ∃ j, j < n+2 ∧ r j = x) ∧
      ((∃ b, ClearsBy_l T b) ↔ ∃ x, Branch_l T x) :=
  ⟨finite_clear_l T,bound_iff_branch_l T⟩

/-- 一棵无枝的闭集实例。允许暂留球改换有限次，首次改换时刻限制总次数。 -/
theoremₛ uniform_fails_l :
    ∃ C, Compact_l C ∧ (∀ r, C r → Legal_l 10 r) ∧
      (∀ n, ∃ r, C r ∧ ∀ x, x < n → ∃ j, j < n+2 ∧ r j = x) ∧
      ¬ ∃ b, Deadlines_l C (fun i j r => r j = i) b := by
  let T : Tree := fun _ => False
  refine ⟨Allowed_l T,allowed_compact_l T,fun _ v => v.legal_l,(horizon_l T).1,?_⟩
  intro b
  obtain ⟨_,p⟩ := (bound_iff_branch_l T).mp b
  exact p 0

end YesMetaZFC.SetTheory.Supertasks.Urn
