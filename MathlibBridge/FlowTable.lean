import FlowPath

/-! # 由一条路径反向构造配对表 -/

open scoped ENNReal
open Filter Topology
namespace YesMetaZFC.Envelopes
noncomputable section
universe u
variable {V : Type u}

structure Along_l (z : ℕ → V) (w : Seq) (p : MeasureTable V) : Prop where
  inj : Function.Injective z
  on : ∀ n, p (z n) (z (n+1)) = w n
  support : ∀ i j, p i j ≠ 0 → ∃ n, z n = i ∧ z (n+1) = j

variable {z : ℕ → V} {w : Seq} {x h : V → ℝ} {p : MeasureTable V} {i : V}

theorem along_l (v : Function.Injective z) (w : Seq) : ∃ p, Along_l z w p := by
  classical
  let edge (n : ℕ) (j : V) := if z (n+1) = j then w n else 0
  let p := Function.extend z edge (fun _ _ => 0)
  refine ⟨p,v,fun n => ?_,fun i j e => ?_⟩
  · unfold p
    rw [v.extend_apply]
    exact ite_eq_left rfl
  by_cases a : ∃ n, z n = i
  · obtain ⟨n,rfl⟩ := a
    refine ⟨n,rfl,?_⟩
    unfold p at e
    rw [v.extend_apply] at e
    exact Classical.byContradiction fun no => e (ite_eq_right no)
  unfold p at e
  rw [Function.extend_apply' _ _ _ a] at e
  exact (e rfl).elim

theorem Along_l.row_l (a : Along_l z w p) (n : ℕ) (C : V → ℝ≥0∞) :
    ∑' j, mass_l p (z n) j * C j = ENNReal.ofReal (w n) * C (z (n+1)) := by
  rw [tsum_eq_single (z (n+1)),mass_l,a.on]
  intro j no
  have zero : p (z n) j = 0 := by
    by_contra b
    obtain ⟨k,l,r⟩ := a.support _ _ b
    have := a.inj l
    subst k
    exact no r.symm
  simp [mass_l,zero]

theorem Along_l.column_l (a : Along_l z w p) (n : ℕ) (C : V → ℝ≥0∞) :
    ∑' j, mass_l p j (z (n+1)) * C j = ENNReal.ofReal (w n) * C (z n) := by
  rw [tsum_eq_single (z n),mass_l,a.on]
  intro j no
  have zero : p j (z (n+1)) = 0 := by
    by_contra b
    obtain ⟨k,l,r⟩ := a.support _ _ b
    have e : k = n := Nat.succ.inj (a.inj r)
    subst k
    exact no l.symm
  simp [mass_l,zero]

theorem Along_l.start_l (a : Along_l z w p) (j : V) : p j (z 0) = 0 := by
  by_contra no
  obtain ⟨k,_,r⟩ := a.support _ _ no
  exact Nat.succ_ne_zero _ (a.inj r)

theorem Along_l.outside_l (a : Along_l z w p) (no : i ∉ Set.range z) (j : V) :
    p i j = 0 ∧ p j i = 0 := by
  constructor
  · by_contra e
    obtain ⟨n,y,_⟩ := a.support _ _ e
    exact no ⟨n,y⟩
  by_contra e
  obtain ⟨n,_,y⟩ := a.support _ _ e
  exact no ⟨n+1,y⟩

theorem Along_l.total_mass_l (a : Along_l z w p) (hw : Law_l w) : ∑' i, intensity_l p i = 1 := by
  have inside : Function.support (intensity_l p) ⊆ Set.range z := by
    intro i h
    by_contra no
    have zero j := (a.outside_l no j).1
    exact h (by simp [intensity_l,Envelopes.mass_l,zero])
  have each n : intensity_l p (z n) = ENNReal.ofReal (w n) := by
    simpa only [intensity_l,mul_one] using a.row_l n (fun _ => 1)
  rw [← a.inj.tsum_eq inside]
  simp only [each]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hw.pos i).le) hw.mass.summable,
    hw.mass.tsum_eq,ENNReal.ofReal_one]

theorem Along_l.flow_l (a : Along_l z w p) (hw : Law_l w) (inc : StrictMono (x ∘ z))
    (hh : ∀ i, 0 ≤ h i) (gain : ∀ n, h (z n) ≤ gain_l w (gaps_l x z) n) :
    GraphLaw_l x h p := by
  have row n : ∑' j, full_l x p (z n) j =
      ENNReal.ofReal (w n) * ENNReal.ofReal (x (z (n+1))-x (z n)) :=
    a.row_l _ (fun j => ENNReal.ofReal (x j-x (z n)))
  have req n : ∑' j, request_l h p (z n) j =
      ENNReal.ofReal (w n) * ENNReal.ofReal (h (z n)) :=
    a.row_l _ (fun _ => ENNReal.ofReal (h (z n)))
  have col n : ∑' j, due_l x h p j (z (n+1)) =
      ENNReal.ofReal (w n) * ENNReal.ofReal (x (z (n+1))-x (z n)+h (z (n+1))) :=
    a.column_l _ (fun j => ENNReal.ofReal (x (z (n+1))-x j+h (z (n+1))))
  refine ⟨?_,?_,hh,a.total_mass_l hw,?_,?_⟩
  · intro i j
    by_cases v : p i j = 0
    · exact v.ge
    obtain ⟨n,rfl,rfl⟩ := a.support _ _ v
    rw [a.on]
    exact (hw.pos n).le
  · intro i j u
    obtain ⟨n,rfl,rfl⟩ := a.support _ _ u.ne'
    exact inc (Nat.lt_succ_self _)
  · intro i
    by_cases mem : i ∈ Set.range z
    · obtain ⟨n,rfl⟩ := mem
      rw [row]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have zero j := (a.outside_l mem j).1
    simp [full_l,mass_l,zero]
  intro i
  by_cases mem : i ∈ Set.range z
  · obtain ⟨n,rfl⟩ := mem
    rw [row,req]
    cases n with
    | zero =>
      have edge := gain 0
      rw [bottom_l hw.pos,gaps_l] at edge
      have zero : (∑' j, due_l x h p j (z 0)) = 0 := by
        simp [due_l,mass_l,a.start_l]
      rw [zero,zero_add]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal edge) _
    | succ n =>
      have y := (gain_lower_l hw.pos (gaps_l x z) (h ∘ z) n).mp (gain _)
      simp only [gaps_l,Function.comp_apply] at y
      have d : x (z n) < x (z (n+1)) := inc (Nat.lt_succ_self n)
      rw [col,← ENNReal.ofReal_mul (hw.pos n).le,← ENNReal.ofReal_mul (hw.pos (n+1)).le,
        ← ENNReal.ofReal_mul (hw.pos (n+1)).le,
        ← ENNReal.ofReal_add
          (mul_nonneg (hw.pos n).le (add_nonneg (sub_nonneg.mpr d.le) (hh _)))
          (mul_nonneg (hw.pos _).le (hh _))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have left j := (a.outside_l mem j).1
  have right j := (a.outside_l mem j).2
  simp [due_l,request_l,full_l,mass_l,left,right]

def Feasible_l (E : V → V → Prop) (x h : V → ℝ) : Prop :=
  ∃ p, GraphLaw_l x h p ∧ ∀ i j, 0 < p i j → E i j

theorem graph_iff_l (E : V → V → Prop) (x : V → ℝ) (hh : ∀ i, 0 ≤ h i) :
    Feasible_l E x h ↔ ∃ (z : ℕ → V) (w : Seq), StrictMono (x ∘ z) ∧
      (∀ n, E (z n) (z (n+1))) ∧ Law_l w ∧
      ∀ n, h (z n) < gain_l w (gaps_l x z) n := by
  constructor
  · rintro ⟨p,hp,ok⟩
    obtain ⟨z,w,l,s,v,g⟩ := graph_to_path_l hp
    exact ⟨z,w,l,fun n => ok _ _ (s n),v,g⟩
  rintro ⟨z,w,l,s,v,g⟩
  have inj : Function.Injective z := fun i j e => l.injective (congrArg x e)
  obtain ⟨p,q⟩ := along_l inj w
  refine ⟨p,q.flow_l v l hh (fun n => (g n).le),fun i j u => ?_⟩
  obtain ⟨n,rfl,rfl⟩ := q.support _ _ u.ne'
  exact s _

/-- 允许网络上全部局部不等式的可实现性，恰好等于存在一条
严格递增路径上的逐边余量与最小权重级数的可和性。 -/
theorem graph_series_l (E : V → V → Prop) (x : V → ℝ) (hh : ∀ i, 0 ≤ h i) :
    Feasible_l E x h ↔ ∃ z : ℕ → V, StrictMono (x ∘ z) ∧
      (∀ n, E (z n) (z (n+1))) ∧ (∀ n, h (z n) < gaps_l x z n) ∧
      Summable (minimal_l (gaps_l x z) (h ∘ z)) := by
  rw [graph_iff_l E x hh]
  constructor
  · rintro ⟨z,w,inc,allowed,v,g⟩
    have pos n : 0 < gaps_l x z n := sub_pos.mpr (inc (Nat.lt_succ_self n))
    have a n : 0 ≤ (h ∘ z) n := hh _
    obtain ⟨r,t,s⟩ := (strict_profile_iff_l pos a).mp ⟨w,v,g⟩
    refine ⟨z,inc,allowed,fun n => ?_,s⟩
    cases n with
    | zero => exact r
    | succ n => exact t n
  rintro ⟨z,inc,allowed,t,s⟩
  have pos n : 0 < gaps_l x z n := sub_pos.mpr (inc (Nat.lt_succ_self n))
  have a n : 0 ≤ (h ∘ z) n := hh _
  obtain ⟨w,v,g⟩ := (strict_profile_iff_l pos a).mpr ⟨t 0,fun n => t _,s⟩
  exact ⟨z,w,inc,allowed,v,g⟩

theorem network_iff_l (E : V → V → Prop) (x : V → ℝ) :
    Feasible_l E x (fun _ => 0) ↔ ∃ z : ℕ → V, StrictMono (x ∘ z) ∧
      (∀ n, E (z n) (z (n+1))) ∧ Summable (fun n => 1/(x (z (n+1))-x (z n))) := by
  constructor
  · rintro ⟨p,hp,ok⟩
    obtain ⟨z,hz,use,s⟩ := graph_reciprocal_l hp
    exact ⟨z,hz,fun n => ok _ _ (use n),s⟩
  rintro ⟨z,inc,allowed,t⟩
  have pos n : 0 < gaps_l x z n := sub_pos.mpr (inc (Nat.lt_succ_self n))
  obtain ⟨w,v,g⟩ := (strict_exchange_iff_l pos).mpr t
  exact (graph_iff_l E x (fun _ => le_rfl)).mpr ⟨z,w,inc,allowed,v,g⟩

end
end YesMetaZFC.Envelopes
