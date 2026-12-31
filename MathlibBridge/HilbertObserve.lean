import HilbertWires

/-! # 三类连续坐标提取时钟、输入和衔接条件 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

namespace Table

variable (v : Table) (d : ℕ)

theorem ledger_clock (s : Finset Entry) :
    gate (d,0) (publicPart (ledger v.wire s)) = weight d * test s d (fun _ => 1) := by
  rw [ledger,map_sum,map_sum,test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨⟨m,i⟩,a⟩ _
  simp only [entries,dep_public,map_smul,smul_eq_mul,clock]
  split <;> ring

theorem ledger_out (s : Finset Entry) :
    gate (d,1) (publicPart (ledger v.wire s)) = weight d * test s d (v.payload d) := by
  rw [ledger,map_sum,map_sum,test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨⟨m,i⟩,a⟩ _
  simp only [entries,dep_public,map_smul,smul_eq_mul,out]
  split <;> ring

theorem ledger_bridge (s : Finset Entry) :
    gate (d,2) (publicPart (ledger v.wire s)) =
      weight d * (test s d (v.label d) - test s (d+1) (v.label d)) := by
  rw [ledger,map_sum,map_sum,test,test,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨⟨m,i⟩,a⟩ _
  simp only [entries,dep_public,map_smul,smul_eq_mul,bridge]
  split <;> split <;> ring

end Table

def Slice (y : Room) := privatePart y = 0 ∧
  (∀ d, gate (d,0) (publicPart y) = weight d) ∧ ∀ d, gate (d,2) (publicPart y) = 0

variable {π : ℕ → Entry} {y : Room} {v : Table}

theorem Settles.coordinate {p : Bank} (h : Settles p π y) (g : Gate) :
    Tendsto (fun n => gate g (publicPart (ledger p (selected π n)))) atTop
      (𝓝 (gate g (publicPart y))) :=
  ((gate g).continuous.comp publicPart.continuous).continuousAt.tendsto.comp h.2

theorem Settles.one (h : Settles v.wire π y) (m : Slice y) (d : ℕ) :
    ∃ i : ℕ, ∀ g : ℕ → ℝ, (∀ i, |g i| ≤ 1) →
      Tendsto (fun n => test (selected π n) d g) atTop (𝓝 (g i)) := by
  obtain ⟨p,k⟩ := h.layers m.1 d
  have u := h.coordinate (d,0)
  simp only [v.ledger_clock,m.2.1] at u
  have a := tendsto_nhds_unique u ((k (fun _ => 1) (fun _ => abs_one.le)).const_mul (weight d))
  have b : (p.card:ℝ) = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at a
    exact mul_left_cancel₀ (weight_pos d).ne' (a.symm.trans (mul_one _).symm)
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by exact_mod_cast b : p.card = 1)
  refine ⟨i,fun g h => ?_⟩
  simpa only [Finset.sum_singleton] using k g h

theorem Settles.decode (h : Settles v.wire π y) (m : Slice y) :
    ∃ p : ℕ → ℕ, (∀ d, v.label d (p d) = v.label d (p (d+1))) ∧
      ∀ d, gate (d,1) (publicPart y) = weight d * v.payload d (p d) := by
  choose p k using h.one m
  refine ⟨p,fun d => ?_,fun d => ?_⟩
  · have u := h.coordinate (d,2)
    simp only [v.ledger_bridge,m.2.2] at u
    have a := tendsto_nhds_unique
      (((k d (v.label d) (v.tags d)).sub
        (k (d+1) (v.label d) (v.tags d))).const_mul (weight d)) u
    exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (weight_pos d).ne')
  have u := h.coordinate (d,1)
  simp only [v.ledger_out] at u
  exact tendsto_nhds_unique u ((k d (v.payload d) (v.bounded d)).const_mul (weight d))

end
end YesMetaZFC.HilbertRange
