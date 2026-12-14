import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Graph
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.SetTheory.InnerModel.Separation.Family

section _merged_0_Member
/-! # rud 输出成员关系的 Δ₀ 定义

成员公式与函数图分开：构造整族输出时，先收集成员真值表，再取参数纤维。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) (k : Ri_sym) in
set_predicate Ri_member_bounds_d / ri_member_m (a b t) in M using hE satisfies ri_member_read_l :=
  ⟪∃ x ∈ (if (ri_left_l k true false) then a else b),
    ∃ y ∈ (if (ri_right_l k true false) then a else b), ri_value_sat_l[k] (a, x, y, t)⟫
@[simp] theoremₛ ri_member_closed_l {n} (k : Ri_sym) (a b t : Term n)
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) (ht : t.freeSupport = []) :
    (ri_member_m k a b t).FreeClosed := by balance [ri_member_m_freeClosed]

theoremₛ ri_member_delta_l .. (k a b t) : (ri_member_m k a b t).IsDelta0 :=
  .existsMem _ (.existsMem _ (ri_value_delta_l ..))

theoremₛ ri_member_sat_l (hKP : M.Models KP) .. (ρ : Env M n) (k a b t) :
    Formula.satisfies ρ (ri_member_m k a b t) ↔ Rd_mem_d (ri_symbol_l k) (a.eval ρ) (b.eval ρ) (a.eval ρ) (t.eval ρ) := by
  have hl : (if ri_left_l k true false then a.eval ρ else b.eval ρ) =
      ri_left_l k (a.eval ρ) (b.eval ρ) := by cases k <;> rfl
  have hr : (if ri_right_l k true false then a.eval ρ else b.eval ρ) =
      ri_right_l k (a.eval ρ) (b.eval ρ) := by cases k <;> rfl
  simp only [ri_member_read_l hKP.1 k, Ri_member_bounds_d, hl, hr]
  obtain_dep ⟨V, hv⟩ := rd_fun_exists_l hKP (ri_symbol_l k) (a.eval ρ) (b.eval ρ) (a.eval ρ)
  exact (((ri_image_value_l k _ _ _ V).mpr hv) (t.eval ρ)).symm.trans (hv (t.eval ρ))

private set_predicate Rd_opair_bounds_d / rd_opair_member_m (a b t) in M :=
  ⟪pair0_sat_l(t, a, a) ∨ pair0_sat_l(t, a, b)⟫

private set_predicate Rd_triple_mem_bounds_d / rd_triple_member_m (a b c t) in M :=
  ⟪pair0_sat_l(t, a, a) ∨ (∃ p ∈ t, kpair0_sat_l(p, b, c) ∧ pair0_sat_l(t, a, p))⟫

private set_predicate Rd_adj_mem_bounds_d / rd_adj_member_m (a b c t) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(t, a) ∨ kpair0_sat_l(t, b, c)⟫

noncomputable def rd_member_m {n} : Rd_sym → Term n → Term n → Term n → Term n → Formula 1 n
  | .pair, a, b, _, t => .disj (Formula.extensionalEq t a) (Formula.extensionalEq t b)
  | .diff, a, b, _, t => .conj (.mem t a) (.neg (.mem t b))
  | .prod, a, b, _, t => ri_member_m .prod a b t
  | .mid, a, b, _, t => ri_member_m .mid a b t
  | .last, a, b, _, t => ri_member_m .last a b t
  | .union, a, _, _, t => Formula.existsMem a (.mem t.weaken .newest)
  | .range, a, b, _, t => ri_member_m .range a b t
  | .mem, a, b, _, t => ri_member_m .mem a b t
  | .fibers, a, b, _, t => ri_member_m .fibers a b t
  | .opair, a, b, _, t => rd_opair_member_m a b t
  | .triple, a, b, c, t => rd_triple_member_m a b c t
  | .adj, a, b, c, t => rd_adj_member_m a b c t
  | .fiber, a, b, _, t => rd_entry0_m t b a

@[simp] theoremₛ rd_member_closed_l .. (k : Rd_sym) (a b c t : Term n)
    (ha hb) (hc : c.freeSupport = []) (ht) :
    (rd_member_m k a b c t).FreeClosed := by
  cases k <;> simp -implicitDefEqProofs [rd_member_m, Definitional.Formula.FreeClosed, ha, hb, hc, ht]

theoremₛ rd_member_delta_l .. (k a b c t) : (rd_member_m k a b c t).IsDelta0 := by
  cases k <;> first
    | exact ri_member_delta_l ..
    | exact .disj (.atom _ _ _) (.atom _ _ _)
    | exact .conj (.mem _ _) (.neg (.mem _ _))
    | exact .existsMem _ (.mem _ _)
    | exact .disj (pair0_delta_l ..) (pair0_delta_l ..)
    | exact .disj (pair0_delta_l ..) (.existsMem _ (.conj (kpair0_delta_l ..) (pair0_delta_l ..)))
    | exact .disj (.atom _ _ _) (kpair0_delta_l ..)
    | exact rd_entry0_delta_l ..

theoremₛ rd_member_sat_l (hKP) .. (ρ k a b c t) :
    Formula.satisfies ρ (rd_member_m k a b c t) ↔ Rd_mem_d k (a.eval ρ) (b.eval ρ) (c.eval ρ) (t.eval ρ) := by
  have singleton (p x : M.Domain) : Pair_d M p x x ↔ M.IsSingletonOf p x := by
    apply forall_congr'; intro z
    exact iff_congr Iff.rfl ⟨fun h => h.elim id id, Or.inl⟩
  cases k <;> first | exact ri_member_sat_l hKP ρ _ a b t | skip
  all_goals simp only [rd_member_m, Rd_mem_d, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_extensionalEq_iff_eq hKP.1, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_existsMem_iff, rd_entry0_sat_l hKP.1, Definitional.Term.eval_weaken,
    rd_opair_member_sat_l hKP.1, rd_triple_member_sat_l hKP.1, rd_adj_member_sat_l hKP.1,
    Rd_opair_bounds_d, Rd_triple_mem_bounds_d, Rd_adj_mem_bounds_d, singleton] <;> try rfl
  constructor
  · exact fun h => h.elim Or.inl (fun ⟨p, _, hp⟩ => Or.inr ⟨p, hp⟩)
  · exact fun h => h.elim Or.inl (fun ⟨p, hp, ht⟩ => Or.inr ⟨p, (ht p).mpr (Or.inr rfl), hp, ht⟩)

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Member

section _merged_1_FamilyBound
/-! # 全部 rud 输出成员的共同传递界

四次无序对扩张容纳有序对和三元组；再加入输入关系的全部纤维。
整个界由有限基实际构造，属于原 rud 闭包。
-/

namespace YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ rt_pair_to_opair_l {U V W}
    (h : ∀ a b p, M.mem a U → M.mem b U → Pair_d M p a b → M.mem p V)
    (g : ∀ a b p, M.mem a V → M.mem b V → Pair_d M p a b → M.mem p W)
    {a b p} (ha : M.mem a U) (hb : M.mem b U) (hp : KPair_d M p a b) : M.mem p W := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := hp
  exact g s t p (h a a s ha ha (fun z => (hs z).trans ⟨Or.inl, fun h => h.elim id id⟩))
    (h a b t ha hb ht) hp

def Rd_pair_step_d (U V : M.Domain) : Prop :=
  M.MemberSubset U V ∧ ∀ a b p, M.mem a U → M.mem b U → Pair_d M p a b → M.mem p V

/-- 只用四次无序对扩张和原关系的纤维即可容纳所有输出的成员。
这项界估计也适用于尚未对整个有限基封闭的传递集。 -/
theoremₛ rd_output_bound_l {U V₁ V₂ V₃ V₄ T} (hu : M.TransitiveSet U)
    (h₁ : Rd_pair_step_d U V₁) (h₂ : Rd_pair_step_d V₁ V₂)
    (h₃ : Rd_pair_step_d V₂ V₃) (h₄ : Rd_pair_step_d V₃ V₄) (incl : M.MemberSubset V₄ T)
    (fiber : ∀ a b t, M.mem a U → M.mem b U → Rd_fiber_d a b t → M.mem t T) :
    ∀ k a b c t, M.mem a U → M.mem b U → M.mem c U → Rd_mem_d k a b c t → M.mem t T := by
  obtain ⟨u₁, p₁⟩ := h₁
  obtain ⟨u₂, p₂⟩ := h₂
  obtain ⟨u₃, p₃⟩ := h₃
  obtain ⟨u₄, p₄⟩ := h₄
  have old x hx := incl x (u₄ x (u₃ x (u₂ x (u₁ x hx))))
  have pair {a b p} (ha : M.mem a U) (hb : M.mem b U) (hp : KPair_d M p a b) :=
    rt_pair_to_opair_l p₁ p₂ ha hb hp
  have triple {a b c t} (ha : M.mem a U) (hb : M.mem b U) (hc : M.mem c U) (ht : Rd_triple_d t a b c) : M.mem t T := by
    obtain_dep ⟨q, hq, ht⟩ := ht
    balance [incl, rt_pair_to_opair_l, u₂, u₁, pair]
  have entry {a x y} (ha : M.mem a U) (h : Rd_entry_d x y a) := rd_entry_transitive_l hu ha h
  intro k a b c t ha hb hc ht
  cases k with
  | pair => exact ht.elim (fun h => h ▸ old a ha) (fun h => h ▸ old b hb)
  | diff => balance [old, hu, ht.1]
  | prod =>
    obtain_dep ⟨x, y, hx, hy, hp⟩ := ht
    balance [incl, u₄, u₃, pair, hu]
  | mid =>
    obtain_dep ⟨x, y, z, hy, he, hp⟩ := ht
    balance [triple, (entry hb he).1, hu, (entry hb he).2]
  | last =>
    obtain_dep ⟨x, y, z, hz, he, hp⟩ := ht
    balance [triple, (entry hb he).1, (entry hb he).2, hu]
  | union => obtain_dep ⟨x, hx, ht⟩ := ht; exact old t (hu x (hu a ha x hx) t ht)
  | range => obtain_dep ⟨x, he⟩ := ht; exact old t (entry ha he).2
  | mem =>
    obtain_dep ⟨x, y, hx, hy, _, hp⟩ := ht
    balance [incl, u₄, u₃, pair, hu]
  | fibers =>
    obtain_dep ⟨y, hy, hf⟩ := ht
    exact fiber a y t ha (hu b hb y hy) hf
  | opair =>
    have bound (hp : Pair_d M t a b) := incl t (u₄ t (u₃ t (u₂ t (p₁ a b t ha hb hp))))
    exact ht.elim (fun hs => incl t (u₄ t (u₃ t (u₂ t (p₁ a a t ha ha
      (fun z => (hs z).trans ⟨Or.inl, fun h => h.elim id id⟩)))))) bound
  | triple =>
    rcases ht with hs | ⟨q, hq, ht⟩
    · exact incl t (u₄ t (u₃ t (u₂ t (p₁ a a t ha ha (fun z => (hs z).trans ⟨Or.inl, fun h => h.elim id id⟩)))))
    · balance [incl, u₄, p₃, u₂, u₁, pair]
  | adj => exact ht.elim (fun h => h ▸ old a ha) (fun hp => incl t (u₄ t (u₃ t (pair hb hc hp))))
  | fiber => exact old t (entry ha ht).1

theoremₛ rd_family_bound_l (hKP : M.Models KP) {C U} (hC : Rd_closed_d C)
    (hU : M.mem U C) (hu) :
    ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.MemberSubset U T ∧
      ∀ k a b c t, M.mem a U → M.mem b U → M.mem c U → Rd_mem_d k a b c t → M.mem t T := by
  obtain_dep ⟨V₁, h₁C, h₁, u₁, p₁⟩ := rt_pair_hull_l hKP hC hU hu
  obtain_dep ⟨V₂, h₂C, h₂, u₂, p₂⟩ := rt_pair_hull_l hKP hC h₁C h₁
  obtain_dep ⟨V₃, h₃C, h₃, u₃, p₃⟩ := rt_pair_hull_l hKP hC h₂C h₂
  obtain_dep ⟨V₄, h₄C, h₄, u₄, p₄⟩ := rt_pair_hull_l hKP hC h₃C h₃
  obtain_dep ⟨F, hFC, hF⟩ := rt_fibers_l hKP hC hU hu
  obtain_dep ⟨T, hTC, hT⟩ := hC.union_l hKP h₄C hFC
  have incl x hx := (hT x).mpr (Or.inl hx)
  have old x hx := incl x (u₄ x (u₃ x (u₂ x (u₁ x hx))))
  refine ⟨T, hTC, ?_, old, rd_output_bound_l hu ⟨u₁, p₁⟩ ⟨u₂, p₂⟩ ⟨u₃, p₃⟩ ⟨u₄, p₄⟩ incl ?_⟩
  · intro t ht x hx
    rcases (hT t).mp ht with ht | ht
    · balance [incl, h₄]
    · obtain_dep ⟨a, b, ha, _, hf⟩ := (hF t).mp ht
      exact old x (rd_entry_transitive_l hu ha ((hf x).mp hx)).1
  · intro a b t ha hb hf
    exact (hT t).mpr (Or.inr ((hF t).mpr ⟨a, b, ha, hb, hf⟩))

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_FamilyBound
