import FlowVisit

/-! # 有无穷多分支的双信封分布，局部收益与一个可用于选路的函数 -/

open scoped ENNReal
open Filter Topology
namespace YesMetaZFC.Envelopes
noncomputable section
universe u
variable {V : Type u}

abbrev MeasureTable (V : Type u) := V → V → ℝ

def mass_l (p : MeasureTable V) (i j : V) := ENNReal.ofReal (p i j)
def full_l (x : V → ℝ) (p : MeasureTable V) (i j : V) :=
  mass_l p i j * ENNReal.ofReal (x j-x i)
def request_l (h : V → ℝ) (p : MeasureTable V) (i j : V) :=
  mass_l p i j * ENNReal.ofReal (h i)
def out_l (x h : V → ℝ) (p : MeasureTable V) (i j : V) :=
  mass_l p i j * ENNReal.ofReal (x j-x i-h i)
def due_l (x h : V → ℝ) (p : MeasureTable V) (i j : V) :=
  mass_l p i j * ENNReal.ofReal (x j-x i+h j)
def total_l (x h : V → ℝ) (p : MeasureTable V) (i : V) :=
  ∑' j, out_l x h p i j
def ratio_l (x h : V → ℝ) (p : MeasureTable V) (i j : V) :=
  due_l x h p i j / total_l x h p j
def intensity_l (p : MeasureTable V) (i : V) := ∑' j, mass_l p i j
def potential_l (x h : V → ℝ) (p : MeasureTable V) (i : V) :=
  visits_l (ratio_l x h p) (intensity_l p) i / total_l x h p i

/-- p(i,j) 是抽到金额 x i < x j 这一对的概率，之后公平地观察一端。
balance 两边均是非负和，包括入边损失、两端上要求的收益、出边收益。
finite 保证每个有正概率的观察点的局部正期望有限。 -/
structure GraphLaw_l (x h : V → ℝ) (p : MeasureTable V) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  ordered : ∀ i j, 0 < p i j → x i < x j
  target : ∀ i, 0 ≤ h i
  norm : ∑' i, intensity_l p i = 1
  finite : ∀ i, ∑' j, full_l x p i j ≠ ∞
  balance : ∀ i, (∑' j, due_l x h p j i) + (∑' j, request_l h p i j) ≤
    ∑' j, full_l x p i j

variable {x h : V → ℝ} {p : MeasureTable V} {i j : V}

theorem GraphLaw_l.out_finite_l (l : GraphLaw_l x h p) (i : V) :
    total_l x h p i ≠ ∞ := by
  have le : total_l x h p i ≤ ∑' j, full_l x p i j :=
    tsum_le_tsum fun j => mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (sub_le_self _ (l.target i))) _
  exact ne_top_of_le_ne_top (l.finite i) le

theorem GraphLaw_l.in_le_l (l : GraphLaw_l x h p) (i : V) :
    (∑' j, due_l x h p j i) ≤ total_l x h p i := by
  have req : (∑' j, request_l h p i j) ≠ ∞ :=
    ne_top_of_le_ne_top (l.finite i) (le_add_self.trans (l.balance i))
  apply ENNReal.le_of_add_le_add_right req
  refine (l.balance i).trans ?_
  rw [total_l,← tsum_add]
  apply tsum_le_tsum
  intro j
  change full_l x p i j ≤ out_l x h p i j + request_l h p i j
  rw [full_l,out_l,request_l,← mul_add]
  apply mul_le_mul_right
  rcases le_total (x j-x i) (h i) with r | r
  · exact (ENNReal.ofReal_le_ofReal r).trans le_add_self
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr r) (l.target i),sub_add_cancel]

theorem zero_mass_l {p : MeasureTable V} {i j : V} (a : ¬ 0 < p i j) : mass_l p i j = 0 :=
  ENNReal.ofReal_eq_zero.mpr (not_lt.mp a)

theorem GraphLaw_l.next_l (l : GraphLaw_l x h p) (use : 0 < p i j) :
    total_l x h p j ≠ 0 := by
  have high : 0 < due_l x h p i j := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr use).ne'
    (ENNReal.ofReal_pos.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr (l.ordered _ _ use))
      (l.target j))).ne')
  exact (high.trans_le ((le_tsum (fun k => due_l x h p k j) i).trans (l.in_le_l j))).ne'

theorem GraphLaw_l.kernel_l (l : GraphLaw_l x h p) : OrderedKernel_l x (ratio_l x h p) := by
  constructor
  · intro i j used
    apply l.ordered
    by_contra e
    apply used
    rw [ratio_l,due_l,zero_mass_l e,zero_mul,ENNReal.div_eq_inv_mul,mul_zero]
  intro j
  unfold ratio_l
  simp only [ENNReal.div_eq_inv_mul,ENNReal.tsum_mul_left]
  have le := mul_le_mul_right (l.in_le_l j) (total_l x h p j)⁻¹
  by_cases v : total_l x h p j = 0
  · rw [v,mul_zero] at le
    rw [v]; exact le.trans zero_le_one
  exact le.trans (le_of_eq (by rw [← ENNReal.div_eq_inv_mul,
    ENNReal.div_self v (l.out_finite_l j)]))

theorem GraphLaw_l.bounded_l (l : GraphLaw_l x h p) (i : V) :
    visits_l (ratio_l x h p) (intensity_l p) i ≤ 1 :=
  l.kernel_l.visits_le_l l.norm.le i

theorem GraphLaw_l.potential_finite_l (l : GraphLaw_l x h p)
    (e : total_l x h p i ≠ 0) : potential_l x h p i ≠ ∞ :=
  ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (l.bounded_l i)) e

theorem GraphLaw_l.live_l (l : GraphLaw_l x h p) :
    ∃ i, total_l x h p i ≠ 0 := by
  by_contra! no
  have z i : intensity_l p i = 0 := by
    apply tsum_eq_zero_iff.mpr
    intro j
    apply zero_mass_l
    exact fun e => l.next_l e (no j)
  have bad := l.norm
  simp [z] at bad

theorem GraphLaw_l.choice_l (l : GraphLaw_l x h p) (active : total_l x h p i ≠ 0) :
    ∃ j, 0 < p i j ∧
      mass_l p i j + due_l x h p i j * potential_l x h p j ≤
        out_l x h p i j * potential_l x h p i := by
  let P := potential_l x h p
  let R := ratio_l x h p
  let Z := visits_l R (intensity_l p)
  let A j := out_l x h p i j * P i
  let B j := mass_l p i j + due_l x h p i j * P j
  have a : ∑' j, A j = Z i := by
    rw [show (∑' j, A j) = (∑' j, out_l x h p i j)*P i from ENNReal.tsum_mul_right]
    exact ENNReal.mul_div_cancel active (l.out_finite_l i)
  have b : ∑' j, B j = Z i := by
    change (∑' j, (mass_l p i j + due_l x h p i j * P j)) = _
    rw [tsum_add,show Z i = intensity_l p i + ∑' j, R i j * Z j from visit_equation_l _ _ _]
    apply congrArg (fun t => intensity_l p i + t)
    apply tsum_congr
    intro j
    change due_l x h p i j * (Z j / total_l x h p j) =
      due_l x h p i j / total_l x h p j * Z j
    rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
    ac_rfl
  have someEdge : ∃ j, 0 < p i j := by
    by_contra! no
    exact active (tsum_eq_zero_iff.mpr fun j => by
      rw [out_l,zero_mass_l (not_lt.mpr (no j)),zero_mul])
  obtain ⟨k,positive⟩ := someEdge
  by_contra no
  have strict j (yes : 0 < p i j) : A j < B j :=
    lt_of_not_ge fun v => no ⟨j,yes,v⟩
  have le j : A j ≤ B j := by
    by_cases pos : 0 < p i j
    · exact (strict j pos).le
    unfold A
    rw [out_l,zero_mass_l pos,zero_mul,zero_mul]
    exact zero_le
  have finite : ∑' j, A j ≠ ∞ := a ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (l.bounded_l i)
  have fail := ENNReal.tsum_lt_tsum finite le (strict k positive)
  exact (a.trans b.symm).not_lt fail

def cost_l (x h : V → ℝ) (p : MeasureTable V) (i : V) := (potential_l x h p i).toReal

theorem GraphLaw_l.select_l (l : GraphLaw_l x h p) (active : total_l x h p i ≠ 0) :
    ∃ j, 0 < p i j ∧ total_l x h p j ≠ 0 ∧
      1+(x j-x i+h j)*cost_l x h p j ≤ (x j-x i-h i)*cost_l x h p i := by
  obtain ⟨j,use,e⟩ := l.choice_l active
  have next := l.next_l use
  refine ⟨j,use,next,?_⟩
  have gap : 0 < x j-x i+h j :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr (l.ordered _ _ use)) (l.target _)
  have scaled : 1+ENNReal.ofReal (x j-x i+h j)*potential_l x h p j ≤
      ENNReal.ofReal (x j-x i-h i)*potential_l x h p i := by
    apply (ENNReal.mul_le_mul_iff_right (a := mass_l p i j)
      (ENNReal.ofReal_pos.mpr use).ne' ENNReal.ofReal_ne_top).mp
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc (mass_l p i j) _ (potential_l _ _ _ i)]
    exact e
  have big : 0 < x j-x i-h i := by
    by_contra! small
    rw [ENNReal.ofReal_eq_zero.mpr small,zero_mul] at scaled
    exact one_ne_zero (le_antisymm (le_trans le_self_add scaled) (zero_le))
  have val := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (l.potential_finite_l active)) scaled
  rw [ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (l.potential_finite_l next)),
    ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal gap.le,
    ENNReal.toReal_ofReal big.le] at val
  exact val

end
end YesMetaZFC.Envelopes
