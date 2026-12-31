import Matching

/-! # 任何两列正负项都可编排出任意零列的有限段数和集 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

noncomputable def paired_l (x y : ℕ → ℝ) (n : ℕ) :=
  if n % 2 = 0 then x (n/2) else -y (n/2)

variable {x y a z : ℕ → ℝ} {p q f g : Plan} {L : ℝ}

theorem paired_even_l (x y : ℕ → ℝ) (i : ℕ) : paired_l x y (2*i) = x i := by
  simp [paired_l,show 2*i/2 = i by omega]

theorem paired_odd_l (x y : ℕ → ℝ) (i : ℕ) : paired_l x y (2*i+1) = -y i := by
  simp [paired_l,show (2*i+1)/2 = i by omega]

theorem padded_limit_l (h : Starts_l g) (v : Pad_l g a z) :
    Ordered_l z L ↔ Ordered_l a L := by
  constructor
  · intro lim
    have e : Tendsto (sums_l z) atTop (𝓝 L) := lim
    have inc : StrictMono g := fun _ _ l => h.strict_l _ _ l
    apply (e.comp inc.tendsto_atTop).congr'
    exact Eventually.of_forall fun n => by
      change sums_l z (g n) = sums_l a n
      rw [sums_total_l,sums_total_l,v.cuts_l h]
  intro lim
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨n,w⟩ := Metric.tendsto_atTop.mp lim ε pe
  refine ⟨g n,fun t l => ?_⟩
  obtain ⟨k,hi,lo,le⟩ := h.here_l l
  change dist (sums_l z t) L < ε
  rcases padded_interval_l h v (k := k) ⟨lo,le⟩ with y|y
  · rw [y]
    exact w _ hi
  rw [y]
  exact w _ (by omega)

structure OrderedShuffle_l (f : Plan) : Prop where
  perm : Function.Bijective f
  positions : ∃ p q, Pairing_l p q ∧ (∀ i, f (p i) = 2*i) ∧ ∀ i, f (q i) = 2*i+1

theorem zero_order_l (u : Supply_l x) (w : Supply_l y)
    (null : Tendsto a atTop (𝓝 0)) :
    ∃ f g z, OrderedShuffle_l f ∧ Starts_l g ∧ Pad_l g a z ∧
      Ordered_l (fun i => paired_l x y (f i)-z i) 0 := by
  obtain ⟨A,B,ch⟩ := chase_l u w a
  obtain ⟨p,q,weave⟩ := weave_l ch.up ch.down
  obtain ⟨f,πf,one,two⟩ := weave.slots_l.zip_l
  obtain ⟨z,v⟩ := pad_l weave.pairedCuts_l a
  have split : Split_l A B p q x y (paired_l x y ∘ f) := by
    refine ⟨weave,fun i => ?_,fun i => ?_⟩
    · rw [Function.comp_apply,one,paired_even_l]
    rw [Function.comp_apply,two,paired_odd_l]
  exact ⟨f,_,z,⟨πf,p,q,weave.slots_l,one,two⟩,weave.pairedCuts_l,v,
    chase_error_l ch u w v split null⟩

theorem universal_l (u : Supply_l x) (w : Supply_l y)
    (null : Tendsto a atTop (𝓝 0)) :
    ∃ f, OrderedShuffle_l f ∧
      (∀ L, Ordered_l (paired_l x y ∘ f) L ↔ Ordered_l a L) ∧
      FixedSums_l (paired_l x y ∘ f) = FixedSums_l a ∧
      ∀ k : ℕ, AllowedSums_l (fun _ => k) (paired_l x y ∘ f) ⊆ AllowedSums_l (fun _ => k) a ∧
        AllowedSums_l (fun _ => k) a ⊆ AllowedSums_l (fun _ => k+1) (paired_l x y ∘ f) := by
  obtain ⟨f,g,z,shuffle,h,v,e⟩ := zero_order_l u w null
  have d : Ordered_l (fun i => (paired_l x y ∘ f) i-z i) 0 := e
  refine ⟨f,shuffle,fun _ => (ordered_zero_l d).trans (padded_limit_l h v),
    packet_spectrum_l h v d,fun k => ?_⟩
  rw [subtract_l d,subtract_l d (k+1)]
  exact pad_width_l h v k

theorem universal_divergent_l (u : Supply_l x) (w : Supply_l y)
    (null : Tendsto a atTop (𝓝 0)) (bad : ¬ Converges_l a) :
    ∃ f, OrderedShuffle_l f ∧ ¬ Converges_l (paired_l x y ∘ f) ∧
      Range_l (paired_l x y ∘ f) = Range_l a := by
  obtain ⟨f,p,h,e,_⟩ := universal_l u w null
  have fail : ¬ Converges_l (paired_l x y ∘ f) :=
    fun ⟨L,v⟩ => bad ⟨L,(h _).mp v⟩
  exact ⟨f,p,fail,by rw [ordered_fixed_l fail,ordered_fixed_l bad,e]⟩

end YesMetaZFC.VellemanReal
