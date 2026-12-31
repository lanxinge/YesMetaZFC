import Visits
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # 同一个目标点的四种读出要求，精确的两个临界基数 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Cardinal

def CofinalFns_l (A : Set Plan) : Prop :=
  ∀ g : Plan, ∃ f ∈ A, ∀ᶠ n in atTop, g n ≤ f n

/-- 经典支配数。 -/
noncomputable def dominatingNumber_l : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ A : Set Plan, #A = κ ∧ CofinalFns_l A}

theorem dominating_witness_l :
    ∃ A : Set Plan, #A = dominatingNumber_l ∧ CofinalFns_l A := by
  let S := {κ : Cardinal.{0} | ∃ A : Set Plan, #A = κ ∧ CofinalFns_l A}
  have nonempty : S.Nonempty :=
    ⟨_,Set.univ,rfl,fun g => ⟨g,Set.mem_univ _,Eventually.of_forall fun _ => le_rfl⟩⟩
  exact csInf_mem nonempty

theorem below_dominating_l (ι : Type) :
    (∀ F : ι → Plan, ¬ Dominates_l F) ↔ #ι < dominatingNumber_l := by
  constructor
  · intro all
    by_contra! bad
    obtain ⟨A,e,u⟩ := dominating_witness_l
    obtain ⟨j⟩ := (Cardinal.le_def A ι).mp (e.le.trans bad)
    let F : ι → Plan := Function.extend j Subtype.val (fun _ _ => 0)
    apply all F
    intro g
    obtain ⟨f,hf,r⟩ := u g
    refine ⟨j ⟨f,hf⟩,?_⟩
    rw [show F (j ⟨f,hf⟩) = f from j.injective.extend_apply _ _ _]
    exact r
  intro small F dom
  have v : CofinalFns_l (Set.range F) := by
    intro g
    obtain ⟨i,h⟩ := dom g
    exact ⟨F i,Set.mem_range_self _,h⟩
  have le : dominatingNumber_l ≤ #(Set.range F) :=
    csInf_le ⟨⊥,fun _ _ => bot_le⟩ ⟨_,rfl,v⟩
  exact small.not_ge (le.trans Cardinal.mk_range_le)

theorem finite_not_dominating_l (ι : Type) [Finite ι] (F : ι → Plan) : ¬ Dominates_l F := by
  classical
  let _ := Fintype.ofFinite ι
  intro dom
  obtain ⟨i,h⟩ := dom (fun n => Finset.univ.sup (fun j => F j n)+1)
  obtain ⟨n,q⟩ := h.exists
  have e : F i n ≤ Finset.univ.sup (fun j => F j n) :=
    Finset.le_sup (f := fun j => F j n) (Finset.mem_univ i)
  omega

theorem finsets_below_l {ι : Type} (small : #ι < dominatingNumber_l) :
    ∀ F : Finset ι → Plan, ¬ Dominates_l F := by
  rcases finite_or_infinite ι with v|v
  · let _ := Fintype.ofFinite ι
    exact finite_not_dominating_l _
  apply (below_dominating_l _).mpr
  rw [Cardinal.mk_finset_of_infinite]
  exact small

variable {ι : Type} {b : Plan}

theorem each_cluster_l (h : Transfer_l b (Cluster_l (ι := ι))) :
    Transfer_l b (Each_l (ι := ι)) := by
  intro σ p a L s
  obtain ⟨f,q,w,v⟩ := h σ p a L s
  exact ⟨f,q,w,cluster_each_l v⟩

/-- 给定同一正的逐步上限，其值趋于无穷，但相对于总项数的亏损无界。
整列保和和共同子列的临界基数都是 b，乘积拓扑聚点和逐个坐标
分别返回的临界基数都是 d。所有排列均需在该族坐标间共用。 -/
theorem four_levels_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) (ι : Type) :
    (Transport_l b ι ↔ #ι < boundingNumber_l) ∧
    (Transfer_l b (Joint_l (ι := ι)) ↔ #ι < boundingNumber_l) ∧
    (Transfer_l b (Cluster_l (ι := ι)) ↔ #ι < dominatingNumber_l) ∧
    (Transfer_l b (Each_l (ι := ι)) ↔ #ι < dominatingNumber_l) := by
  have good : #ι < dominatingNumber_l → Transfer_l b (Cluster_l (ι := ι)) :=
    fun s => visit_l pos esc (finsets_below_l s)
  have bound : Transfer_l b (Each_l (ι := ι)) → #ι < dominatingNumber_l :=
    fun v => (below_dominating_l ι).mp (each_necessary_l loss v)
  exact ⟨(bounding_iff_l pos esc loss).trans (below_bounding_l ι),
    (joint_iff_l pos esc loss).trans (below_bounding_l ι),
    ⟨fun h => bound (each_cluster_l h),good⟩,⟨bound,fun s => each_cluster_l (good s)⟩⟩

/-- 在 b < d 下，所有有限组都可以同时回到零附近，但每一个合法排列
的每条严格递增子列都有无上界的坐标。 -/
theorem product_gap_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) (gap : boundingNumber_l < dominatingNumber_l) :
    ∃ (U : Set Plan) (σ : Plan) (a : U → ℕ → ℝ),
      #U = boundingNumber_l ∧ Function.Bijective σ ∧ (∀ j, Ordered_l (a j ∘ σ) 0) ∧
      (∃ f : Plan, Function.Bijective f ∧ Within_l b f ∧ Cluster_l a f (fun _ => 0)) ∧
      ∀ f : Plan, Function.Bijective f → Within_l b f → ∀ h : Plan, StrictMono h →
        ∃ j, ¬ BddAbove (Set.range (fun i => sums_l (a j ∘ f) (h i))) := by
  obtain ⟨U,e,_⟩ := bounding_witness_l
  have no : ¬ AllBounded_l U := fun h => ((below_bounding_l U).mp h).ne e
  obtain ⟨σ,a,p,zero,fail⟩ := subsequence_obstruction_l loss no
  have v := (four_levels_l pos esc loss U).2.2.1.mpr (e.le.trans_lt gap)
  exact ⟨U,σ,a,e,p,zero,v σ p a (fun _ => 0) zero,fail⟩

end YesMetaZFC.VellemanReal
