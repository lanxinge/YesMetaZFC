import Intervals

/-! # 共同子列与逐个坐标返回的两个必要基数界 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

universe u
variable {ι : Type u} {b : Plan}

def Dominates_l (F : ι → Plan) : Prop :=
  ∀ g : Plan, ∃ j, ∀ᶠ n in atTop, g n ≤ F j n

def Joint_l (a : ι → ℕ → ℝ) (f : Plan) (L : ι → ℝ) : Prop :=
  ∃ h : Plan, StrictMono h ∧ ∀ j, Tendsto (fun i => sums_l (a j ∘ f) (h i)) atTop (𝓝 (L j))

def Cluster_l (a : ι → ℕ → ℝ) (f : Plan) (L : ι → ℝ) : Prop :=
  ∀ J : Finset ι, ∀ ε : ℝ, 0 < ε → ∀ s : ℕ, ∃ t, s ≤ t ∧
    ∀ j ∈ J, dist (sums_l (a j ∘ f) t) (L j) < ε

def Each_l (a : ι → ℕ → ℝ) (f : Plan) (L : ι → ℝ) : Prop :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∀ s : ℕ, ∃ t, s ≤ t ∧ dist (sums_l (a j ∘ f) t) (L j) < ε

def Transfer_l (b : Plan) (P : (ι → ℕ → ℝ) → Plan → (ι → ℝ) → Prop) : Prop :=
  ∀ (σ : Plan), Function.Bijective σ → ∀ (a : ι → ℕ → ℝ) (L : ι → ℝ),
    (∀ j, Ordered_l (a j ∘ σ) (L j)) →
      ∃ f : Plan, Function.Bijective f ∧ Within_l b f ∧ P a f L

theorem cluster_each_l {a : ι → ℕ → ℝ} {f : Plan} {L : ι → ℝ}
    (v : Cluster_l a f L) : Each_l a f L := by
  classical
  intro j ε p s
  obtain ⟨t,l,q⟩ := v {j} ε p s
  exact ⟨t,l,q j (Finset.mem_singleton_self _)⟩

theorem transport_joint_l (u : Transport_l b ι) : Transfer_l b (Joint_l (ι := ι)) := by
  intro σ p a L h
  obtain ⟨f,q,r,v⟩ := u σ p a L h
  exact ⟨f,q,r,id,strictMono_id,v⟩

/-- 任何无界族都产生一个例子。对每个允许的排列及其任意子列，
至少一个坐标在该子列上的读数无上界。 -/
theorem subsequence_obstruction_l (loss : ¬ BoundedLoss_l b) (no : ¬ AllBounded_l ι) :
    ∃ (σ : Plan) (a : ι → ℕ → ℝ), Function.Bijective σ ∧ (∀ j, Ordered_l (a j ∘ σ) 0) ∧
      ∀ f : Plan, Function.Bijective f → Within_l b f → ∀ h : Plan, StrictMono h →
      ∃ j, ¬ BddAbove (Set.range (fun i => sums_l (a j ∘ f) (h i))) := by
  obtain ⟨F,miss⟩ := not_forall.mp no
  obtain ⟨d,σ,s,p,tests⟩ := interval_tests_l (ι := ι) loss
  obtain ⟨a,zero,forces⟩ := tests F
  refine ⟨σ,a,p,zero,fun f πf room h inc => ?_⟩
  obtain ⟨G,v⟩ := forces f πf room
  have idx (m : ℕ) : ∃ n, m ≤ n ∧ d (n+1) ≤ h (d (m+1)) ∧ h (d (m+1)) < d (n+2) :=
    s.active_l (inc.id_le _)
  choose N w using idx
  have bad : ¬ ∀ j, ∀ᶠ m in atTop, F j m ≤ G (N m) := fun u => miss ⟨G ∘ N,u⟩
  obtain ⟨j,r⟩ := not_forall.mp bad
  refine ⟨j,?_⟩
  rintro ⟨c,cap⟩
  obtain ⟨k,big⟩ := exists_nat_gt c
  apply r
  refine eventually_atTop.mpr ⟨k,fun m l => ?_⟩
  by_contra! high
  obtain ⟨up,left,right⟩ := w m
  have hit := v j m (N m) _ up left right high.le
  have lim : sums_l (a j ∘ f) (h (d (m+1))) ≤ c := cap (Set.mem_range_self _)
  have order : (k : ℝ) ≤ N m := Nat.cast_le.mpr (l.trans up)
  linarith

theorem joint_iff_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) : Transfer_l b (Joint_l (ι := ι)) ↔ AllBounded_l ι := by
  refine ⟨fun h => ?_,fun w => transport_joint_l (transport_small_l pos esc w)⟩
  by_contra no
  obtain ⟨σ,a,p,zero,forces⟩ := subsequence_obstruction_l loss no
  obtain ⟨f,q,room,k,inc,v⟩ := h σ p a (fun _ => 0) zero
  obtain ⟨j,fail⟩ := forces f q room k inc
  exact fail (v j).bddAbove_range

theorem dominant_obstruction_l (loss : ¬ BoundedLoss_l b) {F : ι → Plan} (dom : Dominates_l F) :
    ∃ (σ : Plan) (a : ι → ℕ → ℝ), Function.Bijective σ ∧ (∀ j, Ordered_l (a j ∘ σ) 0) ∧
      ∀ f : Plan, Function.Bijective f → Within_l b f →
      ∃ j, Tendsto (sums_l (a j ∘ f)) atTop atTop := by
  obtain ⟨d,σ,s,p,tests⟩ := interval_tests_l (ι := ι) loss
  obtain ⟨a,zero,forces⟩ := tests F
  refine ⟨σ,a,p,zero,fun f πf room => ?_⟩
  obtain ⟨G,v⟩ := forces f πf room
  obtain ⟨j,r⟩ := dom G
  obtain ⟨m,h⟩ := eventually_atTop.mp r
  refine ⟨j,tendsto_atTop.mpr (fun c => ?_)⟩
  obtain ⟨k,big⟩ := exists_nat_gt c
  refine eventually_atTop.mpr ⟨d (m+k+1),fun t l => ?_⟩
  obtain ⟨n,large,start,stop⟩ := s.active_l l
  have e := v j n n t le_rfl start stop (h _ (by omega))
  have above : (k : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  linarith

theorem each_necessary_l (loss : ¬ BoundedLoss_l b) (h : Transfer_l b (Each_l (ι := ι))) :
    ∀ F : ι → Plan, ¬ Dominates_l F := by
  intro F dom
  obtain ⟨σ,a,p,zero,forces⟩ := dominant_obstruction_l loss dom
  obtain ⟨f,q,room,v⟩ := h σ p a (fun _ => 0) zero
  obtain ⟨j,high⟩ := forces f q room
  obtain ⟨s,w⟩ := eventually_atTop.mp (tendsto_atTop.mp high 1)
  obtain ⟨t,l,small⟩ := v j 1 (by norm_num) s
  rw [Real.dist_eq,sub_zero,abs_lt] at small
  exact (w t l).not_gt small.2

end YesMetaZFC.VellemanReal
