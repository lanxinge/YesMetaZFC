import YesMetaZFC.SetTheory.Descriptive.Partition.Size
open scoped YesMetaZFC.Tactic.Slim

/-! # 以一场二色博弈比较两张回答表 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Kb_before_d / kb_before_m (f g) in M :=
  ⟪∀ s t x y, Rd_entry_d(s,x,f) → Rd_entry_d(t,y,g) → x ∈ y⟫

/-- 每位对应一个问题，可以同时携带局面和原着法。 -/
set_predicate Kb_less_d / kb_less_m (κ P f g) in M :=
  ⟪∃ i ∈ κ, Rd_entry_d(i,f,P) ∧ ¬ Rd_entry_d(i,g,P) ∧
    ∀ j ∈ i, (Rd_entry_d(j,f,P) ↔ Rd_entry_d(j,g,P))⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kb_part_d / kb_part_m (τ d b δ f r) in M using J :=
  ⟪Fn0_d(τ,δ,f) ∧ ∀ s i, Kv_cell_d(τ,d,b,s,i) → ∀ x, Rd_entry_d(s,x,f) → Rd_entry_d(i,x,r)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kb_tint_d / kb_tint_m (τ d z o δ κ P r) in M using J :=
  ⟪∃ f g, Kb_part_d(τ,d,z,δ,f,r) ∧ Kb_part_d(τ,d,o,δ,g,r) ∧ Kb_less_d(κ,P,f,g)⟫

structure Kb_two_d (d z o : M.Domain) : Prop where
  ord : M.IsOrdinal d
  zero : M.mem z d
  one : M.mem o d
  lt : M.mem z o
  cases : ∀ b, M.mem b d → b = z ∨ b = o

include Z in
theoremₛ kb_two_l {ω} (hw : M.IsOmega ω) : ∃ d z o, M.mem d ω ∧ Kb_two_d d z o := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,ho,ow⟩ := hw.1.2 z zw
  obtain ⟨d,hd,dw⟩ := hw.1.2 o ow
  refine ⟨d,z,o,dw,(hw.isOrdinal k).mem dw,(hd z).mpr (Or.inl ho.predecessor_mem),
    hd.predecessor_mem,ho.predecessor_mem,?_⟩
  intro b h
  rcases (hd b).mp h with bo | eq
  · exact Or.inl (Z.1.eq_of_same_members _ _ (((ho b).mp bo).resolve_left (hz b)))
  · exact Or.inr (Z.1.eq_of_same_members _ _ eq)

variable {τ ρ d z o δ κ A f g r P : M.Domain} (ot : M.IsOrdinal τ)
  (two : Kb_two_d d z o) (mul : M.IsOrdinalMultiplication I ρ τ d)
include ot

theoremₛ Kb_part_d.unique_l {b} (od : M.IsOrdinal d) (bd : M.mem b d)
    (fn : Fn0_d ρ A r) (left : Kb_part_d I τ d b δ f r) (right : Kb_part_d I τ d b δ g r) : f = g := by
  apply left.1.ext_l Z.1 right.1
  intro s hs
  obtain ⟨i,cell⟩ := kv_cell_l Z ot od bd hs
  obtain ⟨x,_,sx⟩ := left.1.2.1 s hs
  obtain ⟨y,_,sy⟩ := right.1.2.1 s hs
  have eq := (fn0_function_l k fn).1.2 i x y (left.2 s i cell x sx) (right.2 s i cell y sy)
  exact ⟨x,sx,eq.symm ▸ sy⟩

include two mul

theoremₛ kb_concat_l (sub : M.MemberSubset A δ)
    (left : Kp_inc_d τ A f) (right : Kp_inc_d τ A g) (sep : Kb_before_d f g) :
    ∃ r, Kp_inc_d ρ A r ∧ Kb_part_d I τ d z δ f r ∧ Kb_part_d I τ d o δ g r := by
  have zo : z ≠ o := fun eq => KP.mem_irrefl_d k o (eq ▸ two.lt)
  obtainₛ (point) r,fn,read := ⟪i ∈ ρ ↦ x ∈ A | x ∈ A ∧
    ((∃ s, Kv_cell_d(τ,d,z,s,i) ∧ Rd_entry_d(s,x,f)) ∨
     (∃ s, Kv_cell_d(τ,d,o,s,i) ∧ Rd_entry_d(s,x,g)))⟫ using I
  case total =>
    intro i hi
    obtain ⟨b,s,c⟩ := kv_row_l Z ot two.ord mul hi
    rcases two.cases b c.1 with rfl | rfl
    · obtain ⟨x,hx,sx⟩ := left.1.2.1 _ c.2.1
      exact ⟨x,hx,Or.inl ⟨s,c,sx⟩⟩
    · obtain ⟨x,hx,sx⟩ := right.1.2.1 _ c.2.1
      exact ⟨x,hx,Or.inr ⟨s,c,sx⟩⟩
  case unique =>
    rintro i _ x y ⟨_,⟨s,c,sx⟩ | ⟨s,c,sx⟩⟩ ⟨_,⟨t,e,ty⟩ | ⟨t,e,ty⟩⟩
    · exact (fn0_function_l k left.1).1.2 s x y sx ((c.same_l Z ot two.ord e).2.symm ▸ ty)
    · exact (zo (c.same_l Z ot two.ord e).1).elim
    · exact (zo (c.same_l Z ot two.ord e).1.symm).elim
    · exact (fn0_function_l k right.1).1.2 s x y sx ((c.same_l Z ot two.ord e).2.symm ▸ ty)
  refine ⟨r,⟨fn0_of_function_l k fn,?_⟩,
    ⟨left.1.mono_target_l sub,fun s i c x sx => (read i x).mpr
      ⟨c.mem_l Z ot two.ord mul,(left.1.bound_l sx).2,Or.inl ⟨s,c,sx⟩⟩⟩,
    ⟨right.1.mono_target_l sub,fun s i c x sx => (read i x).mpr
      ⟨c.mem_l Z ot two.ord mul,(right.1.bound_l sx).2,Or.inr ⟨s,c,sx⟩⟩⟩⟩
  intro i j x y ix jy ij
  rcases ((read i x).mp ix).2.2 with ⟨s,c,sx⟩ | ⟨s,c,sx⟩ <;>
    rcases ((read j y).mp jy).2.2 with ⟨t,e,ty⟩ | ⟨t,e,ty⟩
  · exact left.2 s t x y sx ty (((c.compare_l Z ot two.ord e).mp ij).resolve_left (KP.mem_irrefl_d k z)).2
  · exact sep s t x y sx ty
  · have ji := (e.compare_l Z ot two.ord c).mpr (Or.inl two.lt)
    have oi := (ZF.ordinalMultiplication_isOrdinal Z I ot two.ord mul).mem (c.mem_l Z ot two.ord mul)
    exact (KP.mem_irrefl_d k i (oi.transitive _ ji _ ij)).elim
  · exact right.2 s t x y sx ty (((c.compare_l Z ot two.ord e).mp ij).resolve_left (KP.mem_irrefl_d k o)).2

noncomputable defₛ Kb_compare_d (τ δ κ : M.Domain) : Prop :=
  ∀ P, ∃ A, M.MemberSubset A δ ∧ Oc_unbounded_d δ A ∧ ∀ f g,
    Kp_inc_d τ A f → Kp_inc_d τ A g → Kb_before_d f g →
    ∀ u v, Kp_inc_d τ A u → Kp_inc_d τ A v → Kb_before_d u v →
      (Kb_less_d κ P f g ↔ Kb_less_d κ P u v)

theoremₛ kb_compare_l (hom : Kp_hom_d ρ δ) : Kb_compare_d τ δ κ := by
  intro P
  letₛ S := ⟪ρ ⟶ δ⟫ using I
  letₛ Q := ⟪r ∈ S | Kb_tint_d(τ,d,z,o,δ,κ,P,r)⟫ using I
  obtain ⟨A,sub,un,color⟩ := hom Q
  have read {r f g} (inc : Kp_inc_d ρ A r)
      (l : Kb_part_d I τ d z δ f r) (u : Kb_part_d I τ d o δ g r) :
      M.mem r Q ↔ Kb_less_d κ P f g := by
    refine (hQ r).trans ⟨?_,fun h => ⟨(hS r).mpr (fn0_function_l k (inc.1.mono_target_l sub)),f,g,l,u,h⟩⟩
    rintro ⟨_,f',g',l',u',h⟩
    exact l'.unique_l Z ot two.ord two.zero inc.1 l ▸ u'.unique_l Z ot two.ord two.one inc.1 u ▸ h
  refine ⟨A,sub,un,?_⟩
  intro f g hf hg fg u v hu hv uv
  obtain ⟨r,hr,l,j⟩ := kb_concat_l Z ot two mul sub hf hg fg
  obtain ⟨s,hs,p,q⟩ := kb_concat_l Z ot two mul sub hu hv uv
  rw [← read hr l j,← read hs p q]
  exact color.elim (fun h => iff_of_true (h _ hr) (h _ hs)) fun h => iff_of_false (h _ hr) (h _ hs)

end YesMetaZFC.SetTheory.Descriptive
