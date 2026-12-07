import YesMetaZFC.SetTheory.InnerModel.Order.Operator
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.InnerModel.Order.JoinOrder

section _merged_0_Hierarchy
/-! # Jensen 有序微层级的内部构造

Js_state 同时递归载体及其序；索引是模型内部的集合。序数索引处的载体将满足
S₀=∅、Sᵅ⁺¹=s(Sᵅ∪{Sᵅ})、Sλ=⋃ᵝ<λ Sᵝ。这里先给出无条件的递归方程。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def js_env_l (a : M.Domain) : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
set_predicate Js_state_d / js_state_m (a p) in M :=
  ⟪binary_pred_anchor_l[(rc_value_s rw_op_s).schema] (rowₛ[], a, p, a)⟫

theorem js_state_env_l (ρ : Env M 0) (a p : M.Domain) :
    (rc_value_s rw_op_s).schema.denote ρ a p ↔ Js_state_d a p :=
  Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s rw_op_s).schema.code)
    (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
theorem js_state_exists_l (hM : M.Models KPi) (a : M.Domain) : ∃ p, Js_state_d a p := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨p, hp⟩ := rc_value_exists_l hM rw_op_s (js_env_l a) (rw_op_total_l hKP _) (rw_op_unique_l hKP _) a
  exact ⟨p, (rc_value_sat_l hKP.1 ..).mpr hp⟩

theorem js_state_unique_l (hM : M.Models KPi) {a p q : M.Domain} (hp : Js_state_d a p) (hq : Js_state_d a q) : p = q :=
  rc_value_unique_l hM rw_op_s (js_env_l a) (rw_op_unique_l (KPi.models_iff_l.mp hM).1 _)
    ((rc_value_sat_l (KPi.models_iff_l.mp hM).1.1 ..).mp hp)
    ((rc_value_sat_l (KPi.models_iff_l.mp hM).1.1 ..).mp hq)

theorem js_state_equation_l (hM : M.Models KPi) {a p : M.Domain} (hp : Js_state_d a p) :
    ∃ Y, Rw_join_d Y p ∧ ∀ q, M.mem q Y ↔ ∃ b, M.mem b a ∧ ∃ r, Js_state_d b r ∧ Rw_state_d r q := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have state b r : Rc_value_d rw_op_s (js_env_l a) b r ↔ Js_state_d b r :=
    (rc_value_sat_l hKP.1 ..).symm.trans Iff.rfl
  obtain_dep ⟨F, _, hf, he⟩ := rc_value_equation_l hM rw_op_s (js_env_l a) (rw_op_unique_l hKP _)
    ((rc_value_sat_l hKP.1 ..).mp hp)
  obtain_dep ⟨X, Y, hx, hy, hp⟩ := (rw_op_sat_l hKP ..).mp hf
  refine ⟨Y, hp, fun q => (hy q).trans ?_⟩
  constructor
  · rintro ⟨r, hrX, hrq⟩
    obtain_dep ⟨b, hbr⟩ := (hx r).mp hrX
    exact ⟨b, ((he b r).mp hbr).1, r, (state b r).mp ((he b r).mp hbr).2, hrq⟩
  · rintro ⟨b, hb, r, hr, hrq⟩
    exact ⟨r, (hx r).mpr ⟨b, (he b r).mpr ⟨hb, (state b r).mpr hr⟩⟩, hrq⟩

noncomputable def Js_value_d (a U R : M.Domain) : Prop := ∃ p, Js_state_d a p ∧ KPair_d M p U R

theorem js_state_pair_l (hM : M.Models KPi) {a p : M.Domain} (hp : Js_state_d a p) : ∃ U R, KPair_d M p U R := by
  obtain_dep ⟨_, ⟨U, R, _, _, hp⟩, _⟩ := js_state_equation_l hM hp
  exact ⟨U, R, hp⟩

theorem js_value_exists_l (hM : M.Models KPi) (a : M.Domain) : ∃ U R, Js_value_d a U R := by
  obtain_dep ⟨p, hp⟩ := js_state_exists_l hM a
  obtain_dep ⟨U, R, hpUR⟩ := js_state_pair_l hM hp
  exact ⟨U, R, p, hp, hpUR⟩
theorem js_value_unique_l (hM : M.Models KPi) {a U R V S : M.Domain} (h : Js_value_d a U R) (g : Js_value_d a V S) :
    U = V ∧ R = S := by
  obtain_dep ⟨p, hp, h⟩ := h
  obtain_dep ⟨q, hq, g⟩ := g
  have he := js_state_unique_l hM hp hq; subst q
  exact kpair_injective_l M h g

theorem js_value_equation_l (hM : M.Models KPi) {a U R : M.Domain} (h : Js_value_d a U R) :
    ∃ Y, Rp_union_d false Y U ∧ Rp_union_d true Y R ∧ ∀ A S,
      Rd_entry_d A S Y ↔ ∃ b, M.mem b a ∧ ∃ V T, Js_value_d b V T ∧ Rw_successor_d V T A S := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨p, hp, hpair⟩ := h
  obtain_dep ⟨Y, hy, hY⟩ := js_state_equation_l hM hp
  refine ⟨Y, (hy.coordinates_l hpair).1, (hy.coordinates_l hpair).2, fun A S => ?_⟩
  constructor
  · rintro ⟨q, hq, hqY⟩
    obtain_dep ⟨b, hb, r, hr, hrq⟩ := (hY q).mp hqY
    obtain_dep ⟨V, T, hrVT⟩ := js_state_pair_l hM hr
    exact_pack ⟨b, hb, V, T, ⟨r, hr, hrVT⟩, (rw_state_pair_l hKP.1 hrVT hq).mp hrq⟩
  · rintro ⟨b, hb, V, T, ⟨r, hr, hrVT⟩, h⟩
    obtain_dep ⟨q, hq⟩ := (kp_pair_l hKP).total A S
    exact ⟨q, hq, (hY q).mpr ⟨b, hb, r, hr, (rw_state_pair_l hKP.1 hrVT hq).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Hierarchy

section _merged_1_CoherenceSyntax
/-! # 有序微层级归纳所用的原公式

同时归纳当前层的良序性及所有前层微后继到当前层的端延拓。
这是背景 KPi 的实际公式归纳实例，索引不作外部良基递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate existing Js_value_d / js_value_m (a U R) in M :=
  ⟪∃ p, js_state_sat_l(a, p) ∧ kpair0_sat_l(p, U, R)⟫

set_predicate Rw_successor_syntax_d / rw_successor_m (U R V S) in M satisfies rw_successor_anchor_read_l :=
  ⟪binary_pred_anchor_l[rw_successor_s.schema] (consₛ(R,constₛ(1,S)), U, V, U)⟫
@[simp] theorem rw_successor_closed_l {n} (U R V S : Term n)
    (hU : U.freeSupport = []) (hR : R.freeSupport = []) (hV : V.freeSupport = []) (hS : S.freeSupport = []) :
    (rw_successor_m U R V S).FreeClosed := binary_pred_closed_l _ _ _ _ (Fin.cases hR (fun _ => hS)) hU hV
theorem rw_successor_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (U R V S : Term n) :
    Formula.satisfies ρ (rw_successor_m U R V S) ↔ Rw_successor_d (U.eval ρ) (R.eval ρ) (V.eval ρ) (S.eval ρ) := by
  rw [rw_successor_m, binary_pred_sat_l, rw_successor_sat_l hKP]
  rfl

set_predicate existing Rw_end_d / rw_end_m (U R V S) in M :=
  ⟪U ⊆ V ∧ (∀ a b, b ∈ U → (rd_entry0_sat_l(a, b, S) ↔ a ∈ U ∧ rd_entry0_sat_l(a, b, R)))⟫

noncomputable def js_coherence_s : UnarySchema 0 where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .imp (KP.ord0_m .newest) (.forallE (.forallE
    (.imp (js_value_m (.bound 2) (.bound 1) .newest)
      (.conj (Formula.isTransitive (.bound 1))
        (.conj (Formula.isSetCodedWellOrder kpair_convention_l .newest (.bound 1))
          (Formula.forallMem (.bound 2) (.forallE (.forallE (.forallE (.forallE
            (.imp (js_value_m (.bound 4) (.bound 3) (.bound 2))
              (.imp (rw_successor_m (.bound 3) (.bound 2) (.bound 1) .newest)
                (rw_end_m (.bound 1) .newest (.bound 6) (.bound 5))))))))))))))

theorem js_coherence_sat_l (hKP : M.Models KP) (ρ : Env M 0) (a : M.Domain) :
    js_coherence_s.denote ρ a ↔ (M.IsOrdinal a → ∀ U R, Js_value_d a U R → M.TransitiveSet U ∧
      M.IsSetCodedWellOrder (kp_pair_l hKP) R U ∧ ∀ b, M.mem b a → ∀ A S V T,
        Js_value_d b A S → Rw_successor_d A S V T → Rw_end_d V T U R) := by
  simp only [schema_eval, js_coherence_s, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
    Formula.satisfies_forall_iff, js_value_sat_l hKP.1, Formula.satisfies_conj_iff,
    Formula.satisfies_isTransitive_iff, Formula.satisfies_isSetCodedWellOrder_iff (kp_pair_l hKP),
    Formula.satisfies_forallMem_iff, rw_successor_formula_l hKP, rw_end_sat_l hKP.1]; rfl

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_CoherenceSyntax

section _merged_2_Coherence
/-! # 每个内部微层都是良序，且前层始终是初段

归纳不变量同时保存所有前层微后继的端延拓。任意两项通过其内部序数索引
比较后可用归纳假设连接，因此极限处可直接应用端延拓链的并定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem js_coherence_l (hM : M.Models KPi) {a U R : M.Domain} (ha : M.IsOrdinal a) (h : Js_value_d a U R) :
    M.TransitiveSet U ∧ M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp hM).1) R U ∧
      ∀ b, M.mem b a → ∀ A S V T, Js_value_d b A S → Rw_successor_d A S V T → Rw_end_d V T U R := by
  let hKP := (KPi.models_iff_l.mp hM).1
  apply (js_coherence_sat_l hKP (js_env_l a) a).mp
    ((KPi.models_iff_l.mp hM).2 js_coherence_s (js_env_l a) ?_ a) ha U R h
  intro b ih
  apply (js_coherence_sat_l hKP (js_env_l a) b).mpr
  intro hb V S hv
  have prev c hc A Q (h : Js_value_d c A Q) :=
    (js_coherence_sat_l hKP (js_env_l a) c).mp (ih c hc) (hb.mem hc) A Q h
  obtain_dep ⟨Y, hu, hr, hy⟩ := js_value_equation_l hM hv
  have good A Q (h : Rd_entry_d A Q Y) : M.TransitiveSet A ∧ M.IsSetCodedWellOrder (kp_pair_l hKP) Q A := by
    obtain_dep ⟨c, hc, D, F, hd, hw⟩ := (hy A Q).mp h
    have hi := prev c hc D F hd
    exact ⟨rw_successor_transitive_l hKP hi.1 hw, (rw_successor_correct_l hKP hi.2.1 hw).2.1⟩
  have bound A Q (h : Rd_entry_d A Q Y) x y (hxy : Rd_entry_d x y Q) : M.mem x A ∧ M.mem y A := by
    obtain_dep ⟨_, _, _, _, _, hw⟩ := (hy A Q).mp h
    exact (rw_successor_bounded_l hw).entry_l hxy
  have chain A Q B T (hA : Rd_entry_d A Q Y) (hB : Rd_entry_d B T Y) :
      Rw_end_d A Q B T ∨ Rw_end_d B T A Q := by
    obtain_dep ⟨c, hc, D, F, hd, hw⟩ := (hy A Q).mp hA
    obtain_dep ⟨d, hdB, G, H, hg, hw'⟩ := (hy B T).mp hB
    rcases hb.wellOrder.linear.compare c hc d hdB with he | hcd | hdc
    · have he := hKP.1.eq_of_same_members c d he; subst d
      obtain ⟨rfl, rfl⟩ := js_value_unique_l hM hd hg
      obtain ⟨rfl, rfl⟩ := rw_successor_unique_l hKP.1 hw hw'
      exact Or.inl (rw_end_refl_l (bound _ _ hA))
    · have hi := prev d hdB G H hg
      exact Or.inl (rw_end_trans_l (hi.2.2 c hcd D F A Q hd hw) (rw_successor_correct_l hKP hi.2.1 hw').2.2)
    · have hi := prev c hc D F hd
      exact Or.inr (rw_end_trans_l (hi.2.2 d hdc G H B T hg hw') (rw_successor_correct_l hKP hi.2.1 hw).2.2)
  have wo := rw_join_wellorder_l hKP hu hr (fun A Q h => (good A Q h).2) bound chain
  refine ⟨?_, wo.1, fun c hc A Q B T hA hw => rw_join_end_l hu hr bound chain ((hy B T).mpr ⟨c, hc, A, Q, hA, hw⟩)⟩
  intro x hx y hyx
  obtain_dep ⟨A, Q, hA, hxA⟩ := (rp_union_entry_l hu x).mp hx
  exact (rp_union_entry_l hu y).mpr ⟨A, Q, hA, (good A Q hA).1 x hxA y hyx⟩

theorem js_value_bounded_l (hM : M.Models KPi) {a U R : M.Domain} (h : Js_value_d a U R) : Rw_bound_d U R := by
  obtain_dep ⟨Y, hu, hr, hy⟩ := js_value_equation_l hM h
  intro p hp
  obtain_dep ⟨A, S, hAS, hpS⟩ := (rp_union_entry_l hr p).mp hp
  obtain_dep ⟨_, _, _, _, _, hw⟩ := (hy A S).mp hAS
  obtain_dep ⟨x, hx, y, hy, hp⟩ := rw_successor_bounded_l hw p hpS
  exact ⟨x, (rp_union_entry_l hu x).mpr ⟨A, S, hAS, hx⟩,
    y, (rp_union_entry_l hu y).mpr ⟨A, S, hAS, hy⟩, hp⟩

theorem js_end_l (hM : M.Models KPi) {a b U R V S : M.Domain} (ha : M.IsOrdinal a) (hb : M.mem b a)
    (hu : Js_value_d b U R) (hv : Js_value_d a V S) : Rw_end_d U R V S := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨A, Q, h⟩ := rw_successor_exists_l hKP U R
  exact rw_end_trans_l (rw_successor_correct_l hKP (js_coherence_l hM (ha.mem hb) hu).2.1 h).2.2
    ((js_coherence_l hM ha hv).2.2 b hb U R A Q hu h)

theorem js_value_mem_l (hM : M.Models KPi) {a b U R V S : M.Domain} (ha : M.IsOrdinal a) (hb : M.mem b a)
    (hu : Js_value_d b U R) (hv : Js_value_d a V S) : M.mem U V := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨A, Q, h⟩ := rw_successor_exists_l hKP U R
  obtain_dep ⟨B, hbU, hbA⟩ := (rw_successor_correct_l hKP (js_coherence_l hM (ha.mem hb) hu).2.1 h).1
  exact ((js_coherence_l hM ha hv).2.2 b hb U R A Q hu h).1 U ((hbA U).mpr (Or.inl hbU.predecessor_mem))

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Coherence
