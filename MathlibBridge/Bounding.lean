import CommonSums
import Mathlib.SetTheory.Cardinal.Order

/-! # 共同保和失败的最小基数

把条件直接写成一族真实数列组成的集合，最小值取 Mathlib 的 Cardinal。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Cardinal

def UnboundedFns_l (A : Set Plan) : Prop :=
  ¬ ∃ g : Plan, ∀ f ∈ A, ∀ᶠ n in atTop, f n ≤ g n

/-- 经典无界数，按最终逐点支配定义。 -/
noncomputable def boundingNumber_l : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ A : Set Plan, #A = κ ∧ UnboundedFns_l A}

theorem bounding_witness_l :
    ∃ A : Set Plan, #A = boundingNumber_l ∧ UnboundedFns_l A := by
  let S := {κ : Cardinal.{0} | ∃ A : Set Plan, #A = κ ∧ UnboundedFns_l A}
  have nonempty : S.Nonempty := by
    refine ⟨_,Set.univ,rfl,?_⟩
    rintro ⟨g,h⟩
    obtain ⟨n,w⟩ := eventually_atTop.mp (h (fun i => g i+1) (Set.mem_univ _))
    exact Nat.not_succ_le_self _ (w n le_rfl)
  exact csInf_mem nonempty

theorem below_bounding_l (ι : Type) :
    AllBounded_l ι ↔ #ι < boundingNumber_l := by
  constructor
  · intro all
    by_contra! bad
    obtain ⟨A,e,u⟩ := bounding_witness_l
    obtain ⟨j⟩ := (Cardinal.le_def A ι).mp (e.le.trans bad)
    let F : ι → Plan := Function.extend j Subtype.val (fun _ _ => 0)
    obtain ⟨g,h⟩ := all F
    apply u
    refine ⟨g,fun f hf => ?_⟩
    have eq : F (j ⟨f,hf⟩) = f := j.injective.extend_apply _ _ _
    rw [← eq]
    exact h _
  intro small F
  by_contra no
  have unb : UnboundedFns_l (Set.range F) := by
    rintro ⟨g,h⟩
    exact no ⟨g,fun i => h (F i) (Set.mem_range_self _)⟩
  have le : boundingNumber_l ≤ #(Set.range F) :=
    csInf_le ⟨⊥,fun _ _ => bot_le⟩ ⟨_,rfl,unb⟩
  exact small.not_ge (le.trans Cardinal.mk_range_le)

/-- A 的成员本身就是实数列。允许为每个 A 中的成员指定自己的极限。 -/
def CommonFailure_l (b : Plan) (A : Set (ℕ → ℝ)) : Prop :=
  ∃ (σ : Plan) (L : A → ℝ), Function.Bijective σ ∧
    (∀ x : A, Ordered_l (x.val ∘ σ) (L x)) ∧
    ¬ ∃ f : Plan, Function.Bijective f ∧ Within_l b f ∧ ∀ x : A, Ordered_l (x.val ∘ f) (L x)

def FailureSizes_l (b : Plan) : Set Cardinal.{0} :=
  {κ | ∃ A : Set (ℕ → ℝ), #A = κ ∧ CommonFailure_l b A}

variable {b : Plan}

theorem CommonFailure_l.no_l {A : Set (ℕ → ℝ)} (v : CommonFailure_l b A) :
    ¬ Transport_l b A := by
  rintro ok
  obtain ⟨σ,L,p,h,no⟩ := v
  exact no (ok σ p Subtype.val L h)

theorem CommonFailure_l.large_l {A : Set (ℕ → ℝ)} (v : CommonFailure_l b A)
    (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b) : boundingNumber_l ≤ #A := by
  by_contra! bad
  exact v.no_l (transport_small_l pos esc ((below_bounding_l A).mpr bad))

theorem least_failure_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) : IsLeast (FailureSizes_l b) boundingNumber_l := by
  constructor
  · obtain ⟨U,e,_⟩ := bounding_witness_l
    have no : ¬ AllBounded_l U := fun h => ((below_bounding_l U).mp h).ne e
    obtain ⟨σ,a,p,zero,forces⟩ := obstruction_l loss no
    have bad : CommonFailure_l b (Set.range a) := by
      refine ⟨σ,fun _ => 0,p,?_,?_⟩
      · rintro ⟨x,j,rfl⟩
        exact zero j
      rintro ⟨f,q,room,h⟩
      obtain ⟨j,v⟩ := forces f q room
      have u : Tendsto (sums_l (a j ∘ f)) atTop (𝓝 0) := h ⟨a j,Set.mem_range_self _⟩
      exact v u.bddAbove_range
    exact ⟨Set.range a,(Cardinal.mk_range_le.trans e.le).antisymm (bad.large_l pos esc),bad⟩
  rintro κ ⟨A,rfl,v⟩
  exact v.large_l pos esc

theorem failure_card_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) : sInf (FailureSizes_l b) = boundingNumber_l :=
  (least_failure_l pos esc loss).csInf_eq

theorem least_single_l (pos : ∀ n, 1 ≤ b (n+1)) (no : ¬ Escapes_l b) :
    IsLeast (FailureSizes_l b) 1 := by
  constructor
  · obtain ⟨y,lim,cond⟩ := conditional_exists_l
    obtain ⟨σ,p,s⟩ := riemann_l lim cond 1
    refine ⟨{y},Cardinal.mk_singleton _,σ,fun _ => 1,p,?_,?_⟩
    · intro x
      rw [Set.mem_singleton_iff.mp x.property]
      exact s
    rintro ⟨f,q,w,h⟩
    have v : (1 : ℝ) ∈ AllowedSums_l b y := ⟨f,q,w,h ⟨y,Set.mem_singleton _⟩⟩
    rw [collapse_on_return_l pos no lim,Set.mem_singleton_iff] at v
    exact one_ne_zero v
  rintro κ ⟨A,rfl,bad⟩
  have clear : Nonempty A := by
    by_contra empty
    obtain ⟨σ,L,p,v,no⟩ := bad
    exact no ⟨id,Function.bijective_id,Within_l.identity_l pos,fun x => (empty ⟨x⟩).elim⟩
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)

theorem no_failure_l (pos : ∀ n, 1 ≤ b (n+1)) (loss : BoundedLoss_l b) :
    FailureSizes_l b = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro κ ⟨A,_,v⟩
  exact v.no_l (transport_all_l pos loss)

/-- 正上限的三分支，包括达到最小值的见证。 -/
theorem common_trichotomy_l (pos : ∀ n, 1 ≤ b (n+1)) :
    (¬ Escapes_l b → IsLeast (FailureSizes_l b) 1) ∧
    (Escapes_l b → ¬ BoundedLoss_l b → IsLeast (FailureSizes_l b) boundingNumber_l) ∧
    (BoundedLoss_l b → FailureSizes_l b = ∅) :=
  ⟨least_single_l pos,least_failure_l pos,no_failure_l pos⟩

end YesMetaZFC.VellemanReal
