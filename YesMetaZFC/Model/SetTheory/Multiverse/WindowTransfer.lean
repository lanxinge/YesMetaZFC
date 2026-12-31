import YesMetaZFC.Model.SetTheory.Multiverse.WindowAlgebra
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 初等嵌入将精确窗口带到新模型，包括旧标记之间新增的点 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u v
variable {M : Structure.{u}}

private set_predicate Empty_d / empty_window_m (D) in M := ⟪∀ y, ¬ y ∈ D⟫
private set_predicate Insert_d / insert_window_m (C D x) in M :=
  ⟪∀ y, y ∈ D ↔ (y ∈ C ∨ Formula.satisfies_extensionalEq_iff_eq(y,x))⟫
private set_predicate Slice_d / slice_m (A X b D) in M :=
  ⟪∀ y ∈ b, ¬ (y ∈ A ↔ y ∈ X) ↔ y ∈ D⟫

variable {N : Structure.{v}} {e : M.Domain → N.Domain}
  {ν A X : M.Domain} {h : Nat → M.Domain} {r : Nat → Prop}
  (Z : M.Models ZF) (ext : Extensional N) (el : Pe_d e)

include el in
theoremₛ mem_map_l {x y} : M.mem x y ↔ N.mem (e x) (e y) :=
  let ρ := (⟨fun _ => y,fun _ => y⟩ : Env M 1).push x
  (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((el _ (by closedₛ) ρ).trans (Formula.satisfies_mem_iff _ _ _))

include el in
theoremₛ Increasing_l.map_l (inc : Increasing_l M ν h) :
    Increasing_l N (e ν) (fun i => e (h i)) :=
  ⟨fun _ => (mem_map_l el).mp (inc.1 _),fun i j v => (mem_map_l el).mp (inc.2 i j v)⟩

private theorem split_l {α : Type u} (n : Nat) (r : Nat → Prop) (f : Nat → α) (x : α) :
    (∃ k, k < n+1 ∧ r k ∧ f k = x) ↔
      (∃ k, k < n ∧ r k ∧ f k = x) ∨ (r n ∧ x = f n) := by
  constructor
  · rintro ⟨k,l,v,s⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact Or.inr ⟨v,s.symm⟩
    · exact Or.inl ⟨k,a,v,s⟩
  · rintro (⟨k,l,v,s⟩ | ⟨v,rfl⟩)
    · exact ⟨k,Nat.lt_succ_of_lt l,v,s⟩
    · exact ⟨n,Nat.lt_succ_self _,v,rfl⟩

include Z ext el in
private theorem finite_image_l (h : Nat → M.Domain) (r : Nat → Prop) (n : Nat) :
    ∃ C, (∀ x, M.mem x C ↔ ∃ k, k < n ∧ r k ∧ h k = x) ∧
      (∀ y, N.mem y (e C) ↔ ∃ k, k < n ∧ r k ∧ e (h k) = y) := by
  induction n with
  | zero =>
    letₛ C := ⟪∅[M]⟫
    let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
    have t := el (empty_window_m .newest) (by closedₛ) ρ
    have empty : Empty_d (e C) :=
      (empty_window_sat_l _ .newest).mp (t.mp ((empty_window_sat_l ρ .newest).mpr hC))
    exact ⟨C,fun x => iff_of_false (hC x) (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l),
      fun y => iff_of_false (empty y) (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨C,c,ce⟩ := ih
    by_cases rn : r n
    · letₛ D := ⟪C ∪ {⌜h n⌝ₛ}⟫
      let ρ : Env M 3 := (⟨fun _ => h n,fun _ => C⟩ : Env M 1).push D |>.push C
      have t := el (insert_window_m .newest (.bound 1) (.bound 2)) (by closedₛ) ρ
      have d : Insert_d (e C) (e D) (e (h n)) :=
        (insert_window_sat_l ext _ _ _ _).mp (t.mp ((insert_window_sat_l Z.1 ρ _ _ _).mpr hD))
      refine ⟨D,?_,?_⟩
      · intro x
        rw [hD,split_l n r h,c,and_iff_right rn]
      · intro x
        rw [d x,split_l n r (fun k => e (h k)),ce,and_iff_right rn]
    · refine ⟨C,?_,?_⟩
      · intro x
        rw [split_l n r h,c]
        simp [rn]
      · intro y
        rw [split_l n r (fun k => e (h k)),ce]
        simp [rn]

include Z ext el in
theoremₛ ExactWindows_l.map_l (read : ExactWindows_l M h A X r) :
    ExactWindows_l N (fun i => e (h i)) (e A) (e X) r := by
  intro k y lt
  obtain ⟨D,d,s⟩ := finite_image_l Z ext el h r k
  let ρ := (((⟨fun _ => D,fun _ => D⟩ : Env M 1).push (h k)).push X).push A
  have before : Slice_d A X (h k) D := fun i l => (read k _ l).trans (d i).symm
  have move := el (slice_m .newest (.bound 1) (.bound 2) (.bound 3)) (by closedₛ) ρ
  have after : Slice_d (e A) (e X) (e (h k)) (e D) :=
    (slice_sat_l _ _ _ _ _).mp (move.mp ((slice_sat_l ρ _ _ _ _).mpr before))
  exact (after y lt).trans (s y)

include Z ext el in
theoremₛ CanRead_l.map_l (read : CanRead_l M h A r) :
    CanRead_l N (fun i => e (h i)) (e A) r := by
  obtain ⟨X,p⟩ := read
  exact ⟨e X,p.map_l Z ext el⟩

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
