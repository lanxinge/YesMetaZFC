import HilbertMoments

/-! # 独立坐标的左右两组有限读数 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def Depends (S : Set ℕ) (f : Signal) : Prop :=
  ∀ x y : Ω, (∀ i ∈ S, x i = y i) → f x = f y

variable {S T : Set ℕ} {f g : Signal}

def reset (S : Set ℕ) (x : (i : S) → Face i.val) : Ω := by
  classical
  exact fun n => if h : n ∈ S then x ⟨n,h⟩ else 0

theorem reset_meas (S : Set ℕ) : Measurable (reset S) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases e : i ∈ S
  · simp only [reset,dite_eq_left e]
    exact measurable_pi_apply (⟨i,e⟩ : S)
  simp only [reset,dite_eq_right e]
  exact measurable_const

theorem Depends.reset_eq (d : Depends S f) :
    (⇑f ∘ reset S) ∘ (fun ω : Ω => fun i : S => get i.val ω) = ⇑f := by
  classical
  funext ω
  apply d
  intro i h
  simp [reset,h,get]

theorem Depends.indep (d : Depends S f) (e : Depends T g) (dis : Disjoint S T) :
    IndepFun f g P := by
  have v := (get_indep.indepFun_set S T dis get_meas).comp
    (f.measurable.comp (reset_meas S)) (g.measurable.comp (reset_meas T))
  rwa [d.reset_eq,e.reset_eq] at v

theorem factor {f g : Signal} (h : IndepFun f g P) :
    expect (f*g) = expect f * expect g :=
  h.integral_mul_eq_mul_integral f.measurable.aestronglyMeasurable
    g.measurable.aestronglyMeasurable

theorem Depends.sum {ι : Type} {s : Finset ι} {u : ι → Signal}
    (h : ∀ i ∈ s, Depends S (u i)) : Depends S (∑ i ∈ s, u i) := by
  intro x y e
  rw [eval_sum,eval_sum]
  exact Finset.sum_congr rfl fun i a => h i a x y e

theorem Depends.sub_const (d : Depends S f) (k : ℝ) : Depends S (f-constant k) := by
  intro x y e
  rw [sub_apply,sub_apply,d x y e,constant_at,constant_at]

theorem Depends.zero (S : Set ℕ) : Depends S 0 := fun _ _ _ => rfl

theorem cross_bound {U V : Signal} (p : ZVal U) (q : ZVal V) (i : IndepFun U V P) :
    2*expect U*expect V ≤ expect ((U+V)*(U+V)-(U+V)) := by
  rw [map_sub,add_mul,mul_add,mul_add,map_add,map_add,map_add,map_add,mul_comm V U,factor i]
  linarith [p.moment,q.moment]

theorem cross_bound_prev {U V : Signal} (p : ZVal U) (q : ZVal V) (i : IndepFun U V P) :
    2*(expect U-1)*expect V ≤ expect ((U+V)*(U+V)-(U+V)) := by
  have h := q.neg.moment
  rw [map_neg,neg_mul_neg] at h
  rw [map_sub,add_mul,mul_add,mul_add,map_add,map_add,map_add,map_add,mul_comm V U,factor i]
  linarith [p.moment]

end
end YesMetaZFC.HilbertRange
