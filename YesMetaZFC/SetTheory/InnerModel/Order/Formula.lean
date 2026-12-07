import YesMetaZFC.SetTheory.InnerModel.Order.Step
import YesMetaZFC.SetTheory.KP.Finite
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Successor
/-! # Jensen 微后继 S(U)=s(U∪{U}) 的规范良序

先将 U 本身放在旧序之后，再按固定运算菜单追加生成像。空序提供实际起点，
整个算子对任意集合输入有唯一输出；良序输入时输出良序并保持端延拓。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rw_empty_order_l (hKP : M.Models KP) {E : M.Domain} (he : ∀ x, ¬ M.mem x E) :
    M.IsSetCodedWellOrder (kp_pair_l hKP) E E := by
  refine ⟨⟨fun p hp => (he p hp).elim, ⟨fun p hp => (he p hp).elim, fun p hp => (he p hp).elim⟩,
    fun p hp => (he p hp).elim⟩, ?_⟩
  intro X hx hn
  obtain_dep ⟨x, hxx⟩ := hn
  exact (he x (hx x hxx)).elim

theorem rw_singleton_order_l (hKP : M.Models KP) {a Y E : M.Domain}
    (hy : Pair_d M Y a a) (he : ∀ x, ¬ M.mem x E) : M.IsSetCodedWellOrder (kp_pair_l hKP) E Y := by
  have eq x hx : x = a := ((hy x).mp hx).elim id id
  have empty x y : ¬ Rd_entry_d x y E := fun ⟨p, _, hp⟩ => he p hp
  refine ⟨⟨fun p hp => (he p hp).elim, ⟨fun x _ => empty x x, fun x _ y _ z _ h => (empty x y h).elim⟩,
    fun x hx y hy => Or.inl ((eq x hx).trans (eq y hy).symm ▸ (fun _ => Iff.rfl))⟩, ?_⟩
  intro X hx hn
  obtain_dep ⟨x, hxx⟩ := hn
  exact ⟨x, hxx, fun y hyy => Or.inl ((eq x (hx x hxx)).trans (eq y (hx y hyy)).symm ▸ (fun _ => Iff.rfl))⟩

noncomputable def Rw_adjoin_d (U R V S : M.Domain) : Prop := ∃ Y E,
  Pair_d M Y U U ∧ (∀ x, ¬ M.mem x E) ∧ M.IsUnionOfTwo V U Y ∧ Rw_rel_d (Rw_append_d U R E) V S

theorem rw_adjoin_exists_l (hKP : M.Models KP) (U R : M.Domain) : ∃ V S, Rw_adjoin_d U R V S := by
  obtain_dep ⟨Y, hy⟩ := KP.exists_pair hKP U U
  obtain_dep ⟨E, he⟩ := KP.exists_empty hKP
  obtain_dep ⟨V, S, hv, hs⟩ := rw_append_exists_l hKP U R Y E
  exact_pack ⟨V, S, Y, E, hy, he, hv, hs⟩

theorem rw_adjoin_unique_l (hE : Extensional M) {U R V S V' S'} (h : Rw_adjoin_d (M := M) U R V S)
    (g : Rw_adjoin_d U R V' S') : V = V' ∧ S = S' := by
  obtain_dep ⟨Y, E, hy, he, hv, hs⟩ := h
  obtain_dep ⟨Y', E', hy', he', hv', hs'⟩ := g
  have heq := hE.eq_of_same_members Y Y' (fun x => (hy x).trans (hy' x).symm); subst Y'
  have heq := hE.eq_of_same_members E E' (fun x => iff_of_false (he x) (he' x)); subst E'
  have heq := hE.eq_of_same_members V V' (fun x => (hv x).trans (hv' x).symm); subst V'
  exact ⟨rfl, hs.unique_l hE hs'⟩

theorem rw_adjoin_carrier_l (hE : Extensional M) {U R V S : M.Domain} (h : Rw_adjoin_d U R V S) : M.SuccessorOf V U := by
  obtain_dep ⟨Y, _, hy, _, hv, _⟩ := h
  intro x
  exact (hv x).trans (or_congr_right ((hy x).trans
    ⟨fun h => (h.elim id id) ▸ (fun _ => Iff.rfl), fun h => Or.inl (hE.eq_of_same_members _ _ h)⟩))

theorem rw_adjoin_bound_l (hKP : M.Models KP) {U R V S : M.Domain} (h : Rw_adjoin_d U R V S) :
    ∀ x y, Rd_entry_d x y S → M.mem x V ∧ M.mem y V := by
  obtain_dep ⟨_, _, _, _, _, hs⟩ := h
  exact fun x y h => ⟨((hs.entry_l hKP).mp h).1, ((hs.entry_l hKP).mp h).2.1⟩

theorem rw_adjoin_correct_l (hKP : M.Models KP) {U R V S : M.Domain}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R U) (h : Rw_adjoin_d U R V S) :
    M.IsSetCodedWellOrder (kp_pair_l hKP) S V ∧ Rw_end_d U R V S := by
  obtain_dep ⟨Y, E, hy, he, hv, hs⟩ := h
  exact ⟨rw_append_wellorder_l hKP hr (rw_singleton_order_l hKP hy he) hv hs, rw_append_end_l hKP hv hs⟩

noncomputable def Rw_successor_d (U R V S : M.Domain) : Prop := ∃ A Q, Rw_adjoin_d U R A Q ∧ Rw_step_d A Q V S
theorem rw_successor_exists_l (hKP : M.Models KP) (U R : M.Domain) : ∃ V S, Rw_successor_d U R V S := by
  obtain_dep ⟨A, Q, ha⟩ := rw_adjoin_exists_l hKP U R
  obtain_dep ⟨V, S, hv⟩ := rw_step_exists_l hKP A Q
  exact_pack ⟨V, S, A, Q, ha, hv⟩
theorem rw_successor_unique_l (hE : Extensional M) {U R V S V' S'} (h : Rw_successor_d (M := M) U R V S)
    (g : Rw_successor_d U R V' S') : V = V' ∧ S = S' := by
  obtain_dep ⟨A, Q, ha, h⟩ := h
  obtain_dep ⟨A', Q', ha', g⟩ := g
  obtain ⟨rfl, rfl⟩ := rw_adjoin_unique_l hE ha ha'
  exact rw_step_unique_l hE h g

theorem rw_successor_correct_l (hKP : M.Models KP) {U R V S : M.Domain}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R U) (h : Rw_successor_d U R V S) :
    (∃ A, M.SuccessorOf A U ∧ Rd_step_d A V) ∧
      M.IsSetCodedWellOrder (kp_pair_l hKP) S V ∧ Rw_end_d U R V S := by
  obtain_dep ⟨A, Q, ha, hs⟩ := h
  have hA := rw_adjoin_correct_l hKP hr ha
  obtain_dep ⟨hv, hS, he⟩ := rw_step_correct_l hKP hA.1 (rw_adjoin_bound_l hKP ha) hs
  exact ⟨⟨A, rw_adjoin_carrier_l hKP.1 ha, hv⟩, hS, rw_end_trans_l hA.2 he⟩

theorem rw_adjoin_transitive_l (hE : Extensional M) {U R A Q : M.Domain}
    (hu : M.TransitiveSet U) (h : Rw_adjoin_d U R A Q) : M.TransitiveSet A := by
  have hs := rw_adjoin_carrier_l hE h
  intro x hx y hy
  exact (hs y).mpr (Or.inl (((hs x).mp hx).elim (fun hx => hu x hx y hy)
    (fun he => hE.eq_of_same_members x U he ▸ hy)))

theorem rw_successor_transitive_l (hKP : M.Models KP) {U R V S : M.Domain}
    (hu : M.TransitiveSet U) (h : Rw_successor_d U R V S) : M.TransitiveSet V := by
  obtain_dep ⟨A, Q, ha, hs⟩ := h
  exact rd_step_transitive_l hKP.1 (rw_adjoin_transitive_l hKP.1 hu ha) (rw_step_carrier_l hKP hs)

theorem rw_successor_bounded_l {U R V S : M.Domain} (h : Rw_successor_d U R V S) : Rw_bound_d V S := by
  obtain_dep ⟨A, Q, ⟨_, _, _, _, _, hq⟩, ⟨_, _, hf⟩⟩ := h
  exact rw_fold_bounded_l hq.bounded_l hf

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Successor

section _merged_1_Formula
/-! # 规范扩张的有界集合图

参数域、函数像和关系表均双向检查，防止证书只记录截断的输出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Rw_domain_bounds_d / rw_domain_m (U P) in M satisfies rw_domain_read_l :=
  ⟪(∀ p ∈ P, ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, rd_triple0_sat_l(p, a, b, c)) ∧
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∃ p ∈ P, rd_triple0_sat_l(p, a, b, c))⟫

theorem rw_domain_delta_l {n} (U P : Term n) : (rw_domain_m U P).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (rd_triple0_delta_l ..)))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.existsMem _ (rd_triple0_delta_l ..)))))
theorem rw_domain_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (U P : Term n) :
    Formula.satisfies ρ (rw_domain_m U P) ↔ Rw_domain_d (U.eval ρ) (P.eval ρ) := by
  rw [rw_domain_read_l hKP.1, Rw_domain_bounds_d]
  constructor
  · rintro ⟨h, g⟩ p
    refine ⟨h p, fun ⟨a, ha, b, hb, c, hc, hp⟩ => ?_⟩
    obtain_dep ⟨q, hq, he⟩ := g a ha b hb c hc
    exact pn_triple_unique_l hKP.1 he hp ▸ hq
  · intro h
    refine ⟨fun p => (h p).mp, fun a ha b hb c hc => ?_⟩
    obtain_dep ⟨q, hq⟩ := (kp_pair_l hKP).total b c
    obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total a q
    exact ⟨p, (h p).mpr ⟨a, ha, b, hb, c, hc, q, hq, hp⟩, q, hq, hp⟩

variable (hKP : M.Models KP) (k : Rd_sym) in
set_predicate Rw_image_bounds_d / rw_image_m (U P Y) in M using hKP satisfies rw_image_read_l :=
  ⟪(∀ y ∈ Y, ∃ p ∈ P, rw_fun_formula_l[k] (U, p, y)) ∧
    (∀ p ∈ P, ∃ y ∈ Y, rw_fun_formula_l[k] (U, p, y))⟫

theorem rw_image_delta_l {n} (k : Rd_sym) (U P Y : Term n) : (rw_image_m k U P Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rw_fun_delta_l ..))) (.forallMem _ (.existsMem _ (rw_fun_delta_l ..)))
theorem rw_image_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (k : Rd_sym) (U P Y : Term n)
    (hp : Rw_domain_d (U.eval ρ) (P.eval ρ)) :
    Formula.satisfies ρ (rw_image_m k U P Y) ↔ Rw_image_d k (U.eval ρ) (P.eval ρ) (Y.eval ρ) := by
  rw [rw_image_read_l hKP k, Rw_image_bounds_d]
  constructor
  · rintro ⟨h, g⟩ x
    refine ⟨h x, fun ⟨p, hp, hx⟩ => ?_⟩
    obtain_dep ⟨y, hy, he⟩ := g p hp
    exact rw_fun_unique_l hKP.1 he hx ▸ hy
  · intro h
    exact ⟨fun x => (h x).mp, fun p hpP => (rw_fun_total_l hKP k ((hp p).mp hpP)).elim
      (fun x hx => ⟨x, (h x).mpr ⟨p, hpP, hx⟩, hx⟩)⟩

noncomputable def rw_table_s {n} (φ : Delta0BinarySchema n) : Delta0BinarySchema n where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .conj (Formula.forallMem .newest (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
    (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 1) .newest)))))
    (Formula.forallMem (.bound 1) (Formula.forallMem (.bound 2)
      (.imp (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 4, by omega⟩) (.bound 1) .newest)
        (rd_entry0_m (.bound 1) .newest (.bound 2)))))
  delta0 := deltaₛ .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.bind_l _)))))
    (.forallMem _ (.forallMem _ (.imp (φ.delta0.bind_l _) (rd_entry0_delta_l ..))))
theorem rw_table_sat_l (hKP : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (X S : M.Domain) :
    (rw_table_s φ).toBinarySchema.denote ρ X S ↔ Rw_rel_d (φ.toBinarySchema.denote ρ) X S := by
  simp only [schema_read, rw_table_s, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_imp_iff, kpair0_sat_l hKP.1, rd_entry0_sat_l hKP.1, binary_pred_sat_l]
  change ((∀ p, M.mem p S → ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ KPair_d M p x y ∧ φ.toBinarySchema.denote ρ x y) ∧
    ∀ x, M.mem x X → ∀ y, M.mem y X → φ.toBinarySchema.denote ρ x y → Rd_entry_d x y S) ↔ _
  constructor
  · rintro ⟨h, g⟩ p
    refine ⟨h p, fun ⟨x, hx, y, hy, hp, hxy⟩ => ?_⟩
    obtain_dep ⟨q, hq, hqS⟩ := g x hx y hy hxy
    exact kpair_unique_l M hKP.1 hq hp ▸ hqS
  · intro h
    exact ⟨fun p => (h p).mp, fun x hx y hy hxy => (h.entry_l hKP).mpr ⟨hx, hy, hxy⟩⟩

noncomputable def rw_table_m {n} (φ : Delta0BinarySchema 3) (a b c X S : Term n) : Formula 1 n :=
  binary_pred_m (rw_table_s φ).toBinarySchema (fun i => if i.val = 0 then a else if i.val = 1 then b else c) X S
@[simp] theorem rw_table_closed_l {n} (φ : Delta0BinarySchema 3) (a b c X S : Term n)
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) (hc : c.freeSupport = [])
    (hX : X.freeSupport = []) (hS : S.freeSupport = []) : (rw_table_m φ a b c X S).FreeClosed := by
  apply binary_pred_closed_l _ _ _ _ _ hX hS
  intro i; split <;> first | assumption | split <;> assumption
theorem rw_table_delta_l {n} (φ : Delta0BinarySchema 3) (a b c X S : Term n) :
    (rw_table_m φ a b c X S).IsDelta0 := (rw_table_s φ).delta0.bind_l _
theorem rw_table_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (φ : Delta0BinarySchema 3) (a b c X S : Term n) :
    Formula.satisfies ρ (rw_table_m φ a b c X S) ↔ Rw_rel_d
      (φ.toBinarySchema.denote ⟨fun i => (if i.val = 0 then a else if i.val = 1 then b else c).eval ρ, ρ.free⟩) (X.eval ρ) (S.eval ρ) := by
  rw [rw_table_m, binary_pred_sat_l, rw_table_sat_l hKP]

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Formula
