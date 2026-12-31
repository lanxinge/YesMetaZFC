import HilbertParameters

/-! # 连续函数的图由逐层前缀核对读取 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def point := TopologicalSpace.denseSeq Baire

def clip (x : Baire) (d : ℕ) := fun i : Fin (d+1) => x i.val

abbrev Pair (d : ℕ) := (Fin (d+1) → ℕ) × (Fin (d+1) → ℕ)
def index (d : ℕ) := Classical.choose (Countable.exists_injective_nat (Pair d))

theorem index_inj (d : ℕ) : Function.Injective (index d) :=
  Classical.choose_spec (Countable.exists_injective_nat (Pair d))

def book (F : Baire → Baire) : Table where
  payload d i := rho (F (point i) d)
  label d i := rho (index d (clip (point i) d,clip (F (point i)) d))
  bounded _ _ := rho_small _
  tags _ _ := rho_small _

theorem label_eq {F : Baire → Baire} {d a b : ℕ} :
    (book F).label d a = (book F).label d b ↔
      ∀ j ≤ d, point a j = point b j ∧ F (point a) j = F (point b) j := by
  simp only [book,rho_inj.eq_iff,(index_inj _).eq_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨x,y⟩ j l
    exact ⟨congrFun x ⟨j,Nat.lt_succ_of_le l⟩,congrFun y ⟨j,Nat.lt_succ_of_le l⟩⟩
  intro h
  exact ⟨funext fun j => (h j.val (by omega)).1,funext fun j => (h j.val (by omega)).2⟩

def Coherent (v : Table) (p : Baire) := ∀ d, v.label d (p d) = v.label d (p (d+1))

theorem choose_codes {F : Baire → Baire} (c : Continuous F) (x : Baire) :
    ∃ p, Coherent (book F) p ∧ ∀ d, (book F).payload d (p d) = rho (F x d) := by
  have dense : DenseRange point := TopologicalSpace.denseRange_denseSeq Baire
  obtain ⟨u,r,lim⟩ := mem_closure_iff_seq_limit.mp (dense x)
  have both (j : ℕ) : ∀ᶠ n in atTop, u n j = x j ∧ F (u n) j = F x j := by
    have a := tendsto_pi_nhds.mp lim j
    have b := tendsto_pi_nhds.mp ((c.tendsto x).comp lim) j
    rw [nhds_discrete,tendsto_pure] at a b
    exact a.and b
  have need d : ∃ i, ∀ j ≤ d, point i j = x j ∧ F (point i) j = F x j := by
    have ev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (d+1),
        u n j = x j ∧ F (u n) j = F x j :=
      (eventually_all_finset _).mpr fun j _ => both j
    obtain ⟨n,h⟩ := ev.exists
    obtain ⟨i,e⟩ := r n
    exact ⟨i,fun j l => by rw [e]; exact h j (Finset.mem_range.mpr (Nat.lt_succ_of_le l))⟩
  choose p h using need
  refine ⟨p,fun d => label_eq.mpr (fun j l => ?_),fun d => ?_⟩
  · have v := h d j l
    have w := h (d+1) j (by omega)
    exact ⟨v.1.trans w.1.symm,v.2.trans w.2.symm⟩
  exact congrArg rho (h d d le_rfl).2

theorem read_codes {F : Baire → Baire} (c : Continuous F) {p : Baire}
    (h : Coherent (book F) p) :
    ∃ x, ∀ d, (book F).payload d (p d) = rho (F x d) := by
  let x : Baire := fun j => point (p j) j
  let y : Baire := fun j => F (point (p j)) j
  have forward (j n : ℕ) (l : j ≤ n) :
      point (p n) j = x j ∧ F (point (p n)) j = y j := by
    induction n, l using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ n v ih =>
      have w := label_eq.mp (h n) j v
      exact ⟨w.1.symm.trans ih.1,w.2.symm.trans ih.2⟩
  have a : Tendsto (point ∘ p) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [nhds_discrete,tendsto_pure]
    exact (eventually_ge_atTop j).mono fun n l => (forward j n l).1
  have b : Tendsto (F ∘ (point ∘ p)) atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [nhds_discrete,tendsto_pure]
    exact (eventually_ge_atTop j).mono fun n l => (forward j n l).2
  have eq := tendsto_nhds_unique b ((c.tendsto x).comp a)
  exact ⟨x,fun d => congrArg rho (congrFun eq d)⟩

theorem necessary {F : Baire → Baire} (c : Continuous F) {π : ℕ → Entry} {y : Room}
    (h : Settles (book F).wire π y) (m : Slice y) : y ∈ target '' Set.range F := by
  obtain ⟨p,l,r⟩ := h.decode m
  obtain ⟨x,w⟩ := read_codes c l
  exact ⟨F x,⟨x,rfl⟩,(determined m (fun d => (r d).trans (congrArg (weight d * ·) (w d)))).symm⟩

end
end YesMetaZFC.HilbertRange
