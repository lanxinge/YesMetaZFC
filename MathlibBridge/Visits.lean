import ReturnTests
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Returns

/-! # 小于支配数时的同时回访 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

universe u
variable {ι : Type u} {b K W R σ τ f : Plan}
open Arrival

/-- 任何小于支配数的函数族都能被一列间隔分别越过无穷多次。 -/
theorem stretch_l (no : ∀ F : ι → Plan, ¬ Dominates_l F)
    (H : ι → Plan) (D : Plan) :
    ∃ r, Starts_l r ∧ (∀ j, D (r j) ≤ r (j+1)) ∧
      ∀ i k, ∃ j, k ≤ j ∧ H i (r j) ≤ r (j+1) := by
  let M (g : Plan) (n : ℕ) := major_l g (n+1)
  have over (g : Plan) (n : ℕ) : g n < M g n := major_above_l g (Nat.lt_succ_self _)
  have mono (g : Plan) (a c : ℕ) (l : a ≤ c) : M g a ≤ M g c :=
    major_mono_l g (Nat.succ_le_succ l)
  let A i := M (H i)
  obtain ⟨g,miss⟩ := not_forall.mp (no (fun i n => A i (A i n)))
  let G := M (fun i => g i + D i + i)
  have grow n : g n + D n + n < G n := over (fun i => g i + D i + i) n
  let r : Plan := Nat.rec 0 (fun _ n => G n)
  have step j : r (j+1) = G (r j) := rfl
  have u : Starts_l r := ⟨rfl,fun i => by rw [step]; have := grow (r i); omega⟩
  refine ⟨r,u,fun j => by rw [step]; have := grow (r j); omega,fun i k => ?_⟩
  by_contra! fail
  apply miss
  refine ⟨i,eventually_atTop.mpr ⟨r k,fun n l => ?_⟩⟩
  obtain ⟨j,a,y,z⟩ := u.here_l l
  have small (p : ℕ) (t : k ≤ p) : r (p+1) ≤ A i (r p) := by
    have e := over (H i) (r p)
    exact (fail p t).le.trans e.le
  have q : G n ≤ G (r (j+1)) := mono _ _ _ z.le
  apply le_trans (show g n ≤ G n by have := grow n; omega)
  rw [← step (j+1)] at q
  have low : r (j+1) ≤ A i n := (small j a).trans (mono (H i) _ _ y)
  have hi : G n ≤ A i (r (j+1)) := q.trans (small (j+1) (by omega))
  exact hi.trans (mono (H i) _ _ low)

theorem small_block_l {a : ι → ℕ → ℝ} (null : ∀ j, Tendsto (a j) atTop (𝓝 0))
    (W : Plan) (high : ∀ m, m < W m) (J : Finset ι) (m : ℕ) :
    ∃ h : ℕ, ∀ u, h ≤ u → ∀ j ∈ J,
      |sums_l (fun i => a j (u-W m+i)) (W m)| ≤ 1/((m : ℝ)+1) := by
  let δ := 1/((m : ℝ)+1)
  have p : (0 : ℝ) < W m := Nat.cast_pos.mpr (by have := high m; omega)
  have good : ∀ᶠ x in atTop, ∀ j ∈ J, ‖a j x‖ ≤ δ/(W m : ℝ) := by
    rw [eventually_all_finset]
    intro j _
    have d : 0 < δ/(W m : ℝ) := div_pos (by unfold δ; positivity) p
    obtain ⟨k,v⟩ := Metric.tendsto_atTop.mp (null j) _ d
    exact eventually_atTop.mpr ⟨k,fun x l => by simpa only [dist_zero_right] using (v x l).le⟩
  obtain ⟨s,w⟩ := eventually_atTop.mp good
  refine ⟨s+W m,fun u l j v => ?_⟩
  have e := norm_sum_le_of_le (Finset.range (W m)) (f := fun i => a j (u-W m+i))
    (n := fun _ => δ/(W m : ℝ)) (fun i _ => w _ (by omega) j v)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ p.ne',Real.norm_eq_abs] at e
  exact e

theorem return_identity_l (d : Design_l b σ K W R) (p : Function.Bijective σ)
    (q : Function.Bijective f) {m u : ℕ} (v : R m+W m ≤ u)
    (x : ℕ → ℝ) (stop : Urn.Gone_l f (K m+W m) = Stop_l σ (K m) (W m) u) :
    sums_l (x ∘ f) (K m+W m) =
      sums_l (x ∘ σ) (K m) + sums_l (fun i => x (u-W m+i)) (W m) := by
  simp only [sums_total_l]
  exact d.identity_l p.1 q.1 v x stop

/-- 可在预给的任意无穷时刻表内实现每个有限投影的任意晚共同回访。 -/
theorem prescribed_visits_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (no : ∀ F : Finset ι → Plan, ¬ Dominates_l F) (p : Function.Bijective σ)
    {a : ι → ℕ → ℝ} {L : ι → ℝ} (s : ∀ j, Ordered_l (a j ∘ σ) (L j))
    (times : ∀ n, n ≤ τ n) :
    ∃ f : Plan, Function.Bijective f ∧ Within_l b f ∧
      ∀ J : Finset ι, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ i, n ≤ τ i ∧
        ∀ j ∈ J, dist (sums_l (a j ∘ f) (τ i)) (L j) < ε := by
  obtain ⟨K,W,R,d,ts⟩ := design_l esc p times
  have null j := permuted_terms_l (a := a j) (L := L j) p (s j)
  choose H h using small_block_l null W (fun m => (d.high m).2.2)
  obtain ⟨r,up,jump,visit⟩ := stretch_l no H (fun m => R m+W m)
  obtain ⟨f,πf,room,sets⟩ := d.assemble_l pos p.1 jump
  refine ⟨f,πf,room,fun J ε pe n => ?_⟩
  have half := half_pos pe
  have free : ∀ᶠ k in atTop, ∀ j ∈ J, dist (sums_l (a j ∘ σ) k) (L j) < ε/2 := by
    rw [eventually_all_finset]
    intro j _
    exact eventually_atTop.mpr (Metric.tendsto_atTop.mp (s j) _ half)
  obtain ⟨k,w⟩ := eventually_atTop.mp free
  obtain ⟨m,v⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) _ half
  obtain ⟨q,l,y⟩ := visit J (k+m+n)
  have rq := up.high_l q
  have large := (d.high (r q)).1
  obtain ⟨i,eq⟩ := ts (r q)
  refine ⟨i,by omega,fun j hj => ?_⟩
  rw [← eq,return_identity_l d p πf (jump q) _ (sets q)]
  have tiny := (h J (r q) _ y j hj).trans_lt (show 1/((r q : ℝ)+1) < ε/2 by
    have c := v (r q) (by omega)
    rw [Real.dist_eq,sub_zero] at c
    exact (le_abs_self _).trans_lt c)
  have tail := w (K (r q)) (by omega) j hj
  rw [abs_lt] at tiny
  rw [Real.dist_eq,abs_lt] at tail ⊢
  constructor <;> linarith

theorem visit_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (no : ∀ F : Finset ι → Plan, ¬ Dominates_l F) : Transfer_l b (Cluster_l (ι := ι)) := by
  intro σ p a L s
  obtain ⟨f,q,r,w⟩ := prescribed_visits_l (τ := id) pos esc no p s (fun _ => le_rfl)
  exact ⟨f,q,r,w⟩

end YesMetaZFC.VellemanReal
