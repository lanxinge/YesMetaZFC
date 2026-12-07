import YesMetaZFC.SetTheory.KP.Natural

/-! # 标准数码

宿主自然数 k 在模型内由空集和 k 次后继唯一表示。数码关系同时给出原语言公式，
供内部语法的固定标签及标准初段的外部刻画使用。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Num_d : Nat → M.Domain → Prop
  | 0, x => ∀ y, ¬ M.mem y x
  | n+1, x => ∃ y, Num_d n y ∧ M.SuccessorOf x y

noncomputable def num_m : (k : Nat) → {n : Nat} → Term n → Formula 1 n
  | 0, _, x => Formula.isEmpty x
  | k+1, _, x => .existsE (.conj (num_m k .newest) (Formula.isSuccessor x.weaken .newest))

@[simp] theorem num_closed_l (k : Nat) {n} (x : Term n) (hx : x.freeSupport = []) :
    (num_m k x).FreeClosed := by
  induction k generalizing n with
  | zero => exact Formula.isEmpty_freeClosed x hx
  | succ k ih =>
    simp only [num_m, Definitional.Formula.FreeClosed]
    exact ⟨ih .newest rfl, Formula.isSuccessor_freeClosed _ _ (by simpa using hx) rfl⟩

theorem num_sat_l (k : Nat) {n} (ρ : Env M n) (x : Term n) :
    Formula.satisfies ρ (num_m k x) ↔ Num_d k (x.eval ρ) := by
  induction k generalizing n with
  | zero => exact Formula.satisfies_isEmpty_iff ρ x
  | succ k ih =>
    simp only [num_m, Num_d, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      ih, Formula.satisfies_isSuccessor_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 用有界量词识别标准数码，供 Δ₀ 绝对性及内部编码使用。 -/
noncomputable def num0_m : (k : Nat) → {n : Nat} → Term n → Formula 1 n
  | 0, _, x => Formula.forallMem x .falsum
  | k+1, _, x => Formula.existsMem x (.conj (num0_m k .newest) (KP.succ0_m x.weaken .newest))

@[simp] theorem num0_closed_l (k : Nat) {n} (x : Term n) (hx : x.freeSupport = []) : (num0_m k x).FreeClosed := by
  induction k generalizing n with
  | zero => simp -implicitDefEqProofs [num0_m, Definitional.Formula.FreeClosed, hx]
  | succ k ih => simp -implicitDefEqProofs [num0_m, Definitional.Formula.FreeClosed, hx, ih]

theorem num0_delta_l (k : Nat) {n} (x : Term n) : (num0_m k x).IsDelta0 := by
  induction k generalizing n with
  | zero => exact .forallMem _ .falsum
  | succ k ih => exact .existsMem _ (.conj (ih _) (KP.succ0_delta_l ..))

theorem num0_sat_l (hE : Extensional M) (k : Nat) {n} (ρ : Env M n) (x : Term n) :
    Formula.satisfies ρ (num0_m k x) ↔ Num_d k (x.eval ρ) := by
  induction k generalizing n with
  | zero => simp only [num0_m, Num_d, Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff]
  | succ k ih =>
    simp only [num0_m, Num_d, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      ih, KP.succ0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy, hs⟩ => ⟨y, hs.predecessor_mem, hy, hs⟩⟩

theorem num_exists_l (hKP : M.Models KP) (k : Nat) : ∃ x : M.Domain, Num_d k x := by
  induction k with
  | zero => exact KP.exists_empty hKP
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := KP.exists_successor hKP x
    exact ⟨y, x, hx, hy⟩

theorem num_unique_l (hE : Extensional M) {k} {x y : M.Domain} (hx : Num_d k x) (hy : Num_d k y) : x = y := by
  induction k generalizing x y with
  | zero => exact hE.eq_of_same_members x y (fun a => ⟨fun h => (hx a h).elim, fun h => (hy a h).elim⟩)
  | succ k ih =>
    obtain_dep ⟨a, ha, hxa⟩ := hx
    obtain_dep ⟨b, hb, hyb⟩ := hy
    have he := ih ha hb
    subst b
    exact hE.eq_of_same_members x y (fun a => (hxa a).trans (hyb a).symm)

theorem num_lt_l (hE : Extensional M) {k l x y} (hx : Num_d k x) (hy : Num_d l y)
    (h : k < l) : M.mem x y := by
  induction l generalizing y with
  | zero => omega
  | succ l ih =>
    obtain_dep ⟨a, ha, hya⟩ := hy
    by_cases hk : k = l
    · subst k
      exact (num_unique_l hE ha hx) ▸ hya.predecessor_mem
    · exact (hya x).mpr (Or.inl (ih ha (by omega)))

theorem num_injective_l (hKP : M.Models KP) {k l} {x : M.Domain} (hk : Num_d k x) (hl : Num_d l x) : k = l := by
  apply Classical.byContradiction
  intro h
  have he : M.mem x x := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact num_lt_l hKP.1 hk hl h
    · exact num_lt_l hKP.1 hl hk h
  exact KP.mem_irrefl_d hKP x he

theorem num_mem_l (hE : Extensional M) {ω k x} (hω : M.IsOmega ω) (hx : Num_d k x) : M.mem x ω := by
  induction k generalizing x with
  | zero =>
    obtain_dep ⟨e, he, heω⟩ := hω.1.1
    exact num_unique_l hE (k := 0) he hx ▸ heω
  | succ k ih =>
    obtain_dep ⟨a, ha, hxa⟩ := hx
    obtain_dep ⟨y, hya, hyω⟩ := hω.1.2 a (ih ha)
    have he := hE.eq_of_same_members y x (fun z => (hya z).trans (hxa z).symm)
    exact he ▸ hyω

/-- 第 k 个标准数码的成员，恰好是索引小于 k 的标准数码。 -/
theorem num_members_l (hE : Extensional M) {k : Nat} {d x : M.Domain}
    (hd : Num_d k d) : M.mem x d ↔ ∃ i : Fin k, Num_d i.val x := by
  induction k generalizing d with
  | zero => exact ⟨fun hx => (hd x hx).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ k ih =>
    obtain_dep ⟨a, ha, hs⟩ := hd
    rw [hs x, ih ha]
    constructor
    · rintro (⟨i, hi⟩ | he)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, (hE.eq_of_same_members x a he).symm ▸ ha⟩
    · rintro ⟨i, hi⟩
      by_cases e : i.val = k
      · exact Or.inr (fun v => (congrArg (M.mem v) (num_unique_l hE (e ▸ hi) ha)).to_iff)
      · exact Or.inl ⟨⟨i.val, by omega⟩, hi⟩

theorem num_natural_l (hE : Extensional M) {k x} (hx : Num_d (M := M) k x) : KP.N0_d x := by
  induction k generalizing x with
  | zero => exact KP.n0_empty_l hx
  | succ k ih => obtain_dep ⟨y, hy, hs⟩ := hx; exact KP.n0_succ_l hE (ih hy) hs

theorem num_lt_iff_l (K : M.Models KP) {i j : Nat} {a b : M.Domain}
    (ha : Num_d i a) (hb : Num_d j b) : M.mem a b ↔ i < j := by
  refine ⟨?_, num_lt_l K.1 ha hb⟩
  intro h
  obtain ⟨k, hk⟩ := (num_members_l K.1 hb).mp h
  exact (num_injective_l K ha hk).symm ▸ k.isLt

end YesMetaZFC.SetTheory.Internal
