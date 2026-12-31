import ProductCard

/-! # 给定同一个自由顺序后，需要预先准备多少个合法排列 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

universe u
variable {b σ f : Plan} {ι : Type u}

/-- 维持的性质可以是收敛，或反复回到目标附近。 -/
def Book_l (b σ : Plan) (ι : Type u) (P : (ℕ → ℝ) → ℝ → Prop) : Prop :=
  ∃ B : ι → Plan, (∀ j, Function.Bijective (B j) ∧ Within_l b (B j)) ∧
    ∀ x : ℕ → ℝ, ∀ L, Ordered_l (x ∘ σ) L → ∃ j, P (x ∘ B j) L

def Return_l (x : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ s : ℕ, ∃ t, s ≤ t ∧ dist (sums_l x t) L < ε

/-- 同一批测试列的自由顺序是 σ。合法排列的行为至少和函数支配一样困难。 -/
def Hard_l (b σ : Plan) :=
  ∃ a : Plan → ℕ → ℝ, (∀ F, Ordered_l (a F ∘ σ) 0) ∧
    ∀ f : Plan, Function.Bijective f → Within_l b f → ∃ G : Plan, ∀ F : Plan,
      (Ordered_l (a F ∘ f) 0 → ∀ᶠ n in atTop, F n ≤ G n) ∧
      (Return_l (a F ∘ f) 0 → ¬ ∀ᶠ n in atTop, G n ≤ F n)

theorem hard_l (loss : ¬ BoundedLoss_l b) : ∃ σ, Function.Bijective σ ∧ Hard_l b σ := by
  obtain ⟨d,σ,u,p,tests⟩ := interval_tests_l (ι := Plan) loss
  obtain ⟨a,zero,forces⟩ := tests id
  refine ⟨σ,p,a,zero,fun f q r => ?_⟩
  obtain ⟨G,w⟩ := forces f q r
  refine ⟨G,fun F => ⟨fun lim => ?_,fun visit dom => ?_⟩⟩
  · have v : Tendsto (sums_l (a F ∘ f)) atTop (𝓝 0) := lim
    obtain ⟨y,c⟩ := v.bddAbove_range
    obtain ⟨k,h⟩ := exists_nat_gt y
    refine eventually_atTop.mpr ⟨k,fun n l => ?_⟩
    by_contra! e
    have g := w F n n (d (n+1)) le_rfl le_rfl (u.starts.2 (n+1)) e.le
    have s : sums_l (a F ∘ f) (d (n+1)) ≤ y := c (Set.mem_range_self _)
    have l1 : (k : ℝ) ≤ n := Nat.cast_le.mpr l
    linarith
  obtain ⟨m,h⟩ := eventually_atTop.mp dom
  obtain ⟨t,u1,u2⟩ := visit 1 one_pos (d (m+1))
  obtain ⟨n,l,left,right⟩ := u.active_l u1
  have e := w F n n t le_rfl left right (h n l)
  rw [Real.dist_eq,sub_zero,abs_lt] at u2
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Hard_l.summation_l (hard : Hard_l b σ) (v : Book_l b σ ι Ordered_l) :
    ∃ G : ι → Plan, Dominates_l G := by
  obtain ⟨B,p,h⟩ := v
  obtain ⟨a,z,w⟩ := hard
  choose G work using fun i => w _ (p i).1 (p i).2
  refine ⟨G,fun F => ?_⟩
  obtain ⟨i,v⟩ := h (a F) 0 (z F)
  exact ⟨i,(work i F).1 v⟩

theorem Hard_l.visiting_l (hard : Hard_l b σ) (v : Book_l b σ ι Return_l) :
    ¬ AllBounded_l ι := by
  obtain ⟨B,p,h⟩ := v
  obtain ⟨a,z,w⟩ := hard
  choose G work using fun i => w _ (p i).1 (p i).2
  intro all
  obtain ⟨F,u⟩ := all G
  obtain ⟨i,v⟩ := h (a F) 0 (z F)
  exact (work i F).2 v (u i)

theorem book_sums_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (p : Function.Bijective σ) {F : ι → Plan} (dom : Dominates_l F) :
    Book_l b σ ι Ordered_l := by
  obtain ⟨r,u⟩ := pace_l pos esc
  choose B D q w read using fun j => thinning_l u (σ := σ) p (F j)
  refine ⟨B,fun j => ⟨q j,w j⟩,fun x L s => ?_⟩
  have null := permuted_terms_l (a := x) (L := L) p s
  choose G h using fun t : ℕ => Metric.tendsto_atTop.mp null ((1/2 : ℝ)^t) (by positivity)
  obtain ⟨j,v⟩ := dom G
  have low : ∀ᶠ t in atTop, ∀ i, F j t ≤ i → ‖x i‖ ≤ (1/2 : ℝ)^t := by
    filter_upwards [v] with t l
    intro i a
    simpa only [dist_zero_right] using (h t i (l.trans a)).le
  have e := sim_limit_l u (read j) (q j) p x low
  have t : Tendsto (sums_l (x ∘ σ)) atTop (𝓝 L) := s
  refine ⟨j,?_⟩
  change Tendsto (sums_l (x ∘ B j)) atTop (𝓝 L)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using e.add (t.comp (pace_tendsto_l u))

theorem unbounded_stretch_l (unb : ¬ AllBounded_l ι) (D : Plan) :
    ∃ r : ι → Plan, (∀ i, Starts_l (r i)) ∧ (∀ i j, D (r i j) ≤ r i (j+1)) ∧
      ∀ H : Plan, ∃ i, ∀ k, ∃ j, k ≤ j ∧ H (r i j) ≤ r i (j+1) := by
  let M (g : Plan) (n : ℕ) := major_l g (n+1)
  have over (g : Plan) (n : ℕ) : g n < M g n := major_above_l g (Nat.lt_succ_self _)
  have mono (g : Plan) (a c : ℕ) (l : a ≤ c) : M g a ≤ M g c :=
    major_mono_l g (Nat.succ_le_succ l)
  obtain ⟨F,miss⟩ := not_forall.mp unb
  let G i := M (fun n => F i n + D n + n)
  let r (i : ι) : Plan := Nat.rec 0 (fun _ n => G i n)
  have grow i n : F i n + D n + n < G i n := over (fun n => F i n + D n + n) n
  have step i j : r i (j+1) = G i (r i j) := rfl
  have starts i : Starts_l (r i) :=
    ⟨rfl,fun j => by rw [step]; have := grow i (r i j); omega⟩
  refine ⟨r,starts,fun i j => by rw [step]; have := grow i (r i j); omega,fun H => ?_⟩
  have bad : ¬ ∀ i, ∀ᶠ n in atTop, F i n ≤ M H (M H n) :=
    fun h => miss ⟨fun n => M H (M H n),h⟩
  obtain ⟨i,no⟩ := not_forall.mp bad
  refine ⟨i,fun k => ?_⟩
  by_contra! fail
  apply no
  refine eventually_atTop.mpr ⟨r i k,fun n l => ?_⟩
  obtain ⟨j,a,y,z⟩ := (starts i).here_l l
  have small (p : ℕ) (v : k ≤ p) : r i (p+1) ≤ M H (r i p) :=
    (fail p v).le.trans (over H _).le
  have q : G i n ≤ G i (r i (j+1)) := mono _ _ _ z.le
  apply le_trans (show F i n ≤ G i n by have := grow i n; omega)
  rw [← step i (j+1)] at q
  have low : r i (j+1) ≤ M H n := (small j a).trans (mono H _ _ y)
  have hi : G i n ≤ M H (r i (j+1)) := q.trans (small (j+1) (by omega))
  exact hi.trans (mono H _ _ low)

theorem book_visits_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (p : Function.Bijective σ) (unb : ¬ AllBounded_l ι) :
    Book_l b σ ι Return_l := by
  obtain ⟨K,W,R,d,_⟩ := design_l (τ := id) esc p (fun _ => le_rfl)
  obtain ⟨r,up,jump,catchUp⟩ := unbounded_stretch_l unb (fun m => R m+W m)
  choose B full room sets using fun i => d.assemble_l pos p.1 (jump i)
  refine ⟨B,fun j => ⟨full j,room j⟩,fun a L s => ?_⟩
  have null := permuted_terms_l (a := a) (L := L) p s
  let J : Finset Unit := {()}
  choose H h using small_block_l (a := fun _ : Unit => a) (fun _ => null)
    W (fun m => (d.high m).2.2) J
  obtain ⟨i,visit⟩ := catchUp H
  refine ⟨i,fun ε pe n => ?_⟩
  obtain ⟨k,w⟩ := Metric.tendsto_atTop.mp s _ (half_pos pe)
  obtain ⟨m,v⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) _ (half_pos pe)
  obtain ⟨q,l,y⟩ := visit (k+m+n)
  have rq := (up i).high_l q
  have large := (d.high (r i q)).1
  refine ⟨K (r i q)+W (r i q),by omega,?_⟩
  rw [return_identity_l d p (full i) (jump i q) _ (sets i q)]
  have tiny := (h (r i q) _ y () (Finset.mem_singleton_self _)).trans_lt
    (show 1/((r i q : ℝ)+1) < ε/2 by
      have c := v (r i q) (by omega)
      rw [Real.dist_eq,sub_zero] at c
      exact (le_abs_self _).trans_lt c)
  have tail : dist (sums_l (a ∘ σ) (K (r i q))) L < ε/2 :=
    w (K (r i q)) (by omega)
  rw [abs_lt] at tiny
  rw [Real.dist_eq,abs_lt] at tail ⊢
  constructor <;> linarith

open Cardinal

/-- 在一份固定的 σ 上，预先备好排列族再逐条挑选。
保和需要 d 个，保聚点只需要 b 个，两个基数对该 σ 都最优。 -/
theorem dual_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) :
    ∃ σ, Function.Bijective σ ∧ ∀ ι : Type,
      (Book_l b σ ι Ordered_l ↔ dominatingNumber_l ≤ #ι) ∧
      (Book_l b σ ι Return_l ↔ boundingNumber_l ≤ #ι) := by
  obtain ⟨σ,p,h⟩ := hard_l loss
  refine ⟨σ,p,fun ι => ⟨⟨fun good => ?_,fun big => ?_⟩,⟨fun good => ?_,fun big => ?_⟩⟩⟩
  · obtain ⟨G,q⟩ := h.summation_l good
    exact le_of_not_gt fun a => (below_dominating_l ι).mpr a G q
  · have no : ¬ ∀ F : ι → Plan, ¬ Dominates_l F :=
      fun v => big.not_gt ((below_dominating_l _).mp v)
    obtain ⟨F,w⟩ := not_forall.mp no
    exact book_sums_l pos esc p (not_not.mp w)
  · exact le_of_not_gt fun a => h.visiting_l good ((below_bounding_l ι).mpr a)
  exact book_visits_l pos esc p (fun v => big.not_gt ((below_bounding_l ι).mp v))

end YesMetaZFC.VellemanReal
