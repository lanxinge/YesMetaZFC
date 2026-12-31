import Band
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.BlockWidth

/-! # 有限段数重排的和集在插零和零和扰动下不变 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

variable {f p g : Plan} {a b z : ℕ → ℝ} {L : ℝ} {k : ℕ}

theorem keeps_l (q : Function.Bijective f) (w : Within_l (fun _ => k) f)
    (s : Ordered_l a L) : Ordered_l (a ∘ f) L := by
  apply (real_limit_l _ _).mpr
  intro ε pos
  let δ := ε/(2*k+2 : ℝ)
  have big : (0 : ℝ) < 2*k+2 := by positivity
  have d : 0 < δ := div_pos pos big
  have tiny : δ*(2*k+2) = ε := div_mul_cancel₀ _ big.ne'
  obtain ⟨N,r⟩ := s.band_l δ d
  have band i (l : N ≤ i) : L-δ ≤ Arrival.total_l a i ∧ Arrival.total_l a i ≤ L+δ := by
    simpa only [sums_total_l] using r i l
  obtain ⟨n,v⟩ := bounds_l q N
  refine ⟨n,fun t l => ?_⟩
  have bnd := (w t).weaken_l (show k ≤ k+1 from Nat.le_succ _)
  obtain ⟨lo,hi⟩ := reading_band_l q band (v _ l) bnd
  constructor <;> linarith

theorem ordered_fixed_l (bad : ¬ Converges_l a) : Range_l a = FixedSums_l a := by
  apply Set.Subset.antisymm (fixed_subset_l a)
  rintro L ⟨K,f,q,w,l⟩
  have ok : Preserving_l f := by
    rintro x ⟨s,v⟩
    exact ⟨s,keeps_l q w v⟩
  exact ⟨f,⟨q,ok,a,bad,L,l⟩,l⟩

theorem ordered_zero_l (d : Ordered_l (fun i => a i-b i) 0) :
    Ordered_l a L ↔ Ordered_l b L := by
  have eq : Tendsto (fun t => sums_l a t - sums_l b t) atTop (𝓝 0) := by
    simpa only [Ordered_l,sums_l,Finset.sum_sub_distrib] using d
  change Tendsto (sums_l a) atTop (𝓝 L) ↔ Tendsto (sums_l b) atTop (𝓝 L)
  constructor
  · intro s
    simpa only [sub_sub_cancel,sub_zero] using s.sub eq
  intro s
  simpa only [sub_add_cancel,zero_add] using eq.add s

theorem subtract_l (d : Ordered_l (fun i => a i-b i) 0) (k : ℕ) :
    AllowedSums_l (fun _ => k) a = AllowedSums_l (fun _ => k) b := by
  apply Set.ext
  intro L
  constructor
  · rintro ⟨f,q,w,s⟩
    exact ⟨f,q,w,(ordered_zero_l (a := a ∘ f) (b := b ∘ f) (keeps_l q w d)).mp s⟩
  rintro ⟨f,q,w,s⟩
  exact ⟨f,q,w,(ordered_zero_l (a := a ∘ f) (b := b ∘ f) (keeps_l q w d)).mpr s⟩

theorem compressed_sums_l (c : Compress_l g f p) (v : Pad_l g a z) :
    Ordered_l (z ∘ f) L ↔ Ordered_l (a ∘ p) L := by
  have eq t : sums_l (z ∘ f) t = sums_l (a ∘ p) (seen_l g f t) := by
    rw [sums_total_l,sums_total_l,c.sum_l v]
  change Tendsto (sums_l (z ∘ f)) atTop (𝓝 L) ↔ Tendsto (sums_l (a ∘ p)) atTop (𝓝 L)
  constructor
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro ε pos
    obtain ⟨N,w⟩ := Metric.tendsto_atTop.mp h _ pos
    refine ⟨N,fun k l => ?_⟩
    obtain ⟨t,u,e⟩ := c.cofinal_l k
    rw [← e,← eq]
    exact w t (l.trans u)
  intro h
  have lim : Tendsto (seen_l g f) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr (c.escapes_l b)
  exact (h.comp lim).congr' (Eventually.of_forall fun t => (eq t).symm)

theorem pad_width_l (u : Starts_l g) (v : Pad_l g a z) (k : ℕ) :
    AllowedSums_l (fun _ => k) z ⊆ AllowedSums_l (fun _ => k) a ∧
      AllowedSums_l (fun _ => k) a ⊆ AllowedSums_l (fun _ => k+1) z := by
  constructor
  · rintro L ⟨f,q,w,s⟩
    obtain ⟨p,c⟩ := compress_l u q
    exact ⟨p,c.full_l q,c.pieces_l u w,(compressed_sums_l c v).mp s⟩
  rintro L ⟨p,q,w,s⟩
  obtain ⟨h,f,c⟩ := expand_l u q
  exact ⟨f,c.full_l,c.pieces_l w,(compressed_sums_l c.compress_l v).mpr s⟩

theorem packet_spectrum_l (u : Starts_l g) (v : Pad_l g a z)
    (d : Ordered_l (fun i => b i - z i) 0) :
    FixedSums_l b = FixedSums_l a := by
  apply Set.ext
  intro L
  constructor
  · rintro ⟨k,h⟩
    rw [subtract_l d k] at h
    exact ⟨k,(pad_width_l u v k).1 h⟩
  rintro ⟨k,h⟩
  refine ⟨k+1,?_⟩
  rw [subtract_l d (k+1)]
  exact (pad_width_l u v k).2 h

end YesMetaZFC.VellemanReal
