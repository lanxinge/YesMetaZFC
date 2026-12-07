import YesMetaZFC.SetTheory.InnerModel.Order.HistoryLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Access
/-! # 有序微层的局部覆盖与规范序数截口

可见的完整历史把“某微层属于 C”化为 C 上的有界查询。收集这些索引得到
真实序数；若这些微层覆盖 C，便直接识别 C 为该序数处的微层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Js_rep_d (C : M.Domain) : Prop := ∃ a R, M.IsOrdinal a ∧ Js_value_d a C R
noncomputable def Js_access_d (C x : M.Domain) : Prop :=
  ∃ a U R, M.IsOrdinal a ∧ Js_value_d a U R ∧ M.mem U C ∧ M.mem x U

theorem js_comparable_l (hM : M.Models KPi) {a b U R V S : M.Domain}
    (ha : M.IsOrdinal a) (hb : M.IsOrdinal b) (hu : Js_value_d a U R) (hv : Js_value_d b V S) :
    Rw_end_d U R V S ∨ Rw_end_d V S U R := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rcases Structure.IsOrdinal.trichotomy hKP.1 ha hb (KP.difference_exists_d hKP)
    (KP.intersection_exists_d hKP a b) with he | hab | hba
  · have he := hKP.1.eq_of_same_members a b he; subst b
    obtain ⟨rfl, rfl⟩ := js_value_unique_l hM hu hv
    exact Or.inl (rw_end_refl_l (fun _ _ h => (js_value_bounded_l hM hu).entry_l h))
  · exact Or.inl (js_end_l hM hb hab hu hv)
  · exact Or.inr (js_end_l hM ha hba hv hu)

theorem js_access_pair_l (hM : M.Models KPi) {C x y : M.Domain} (hx : Js_access_d C x) (hy : Js_access_d C y) :
    ∃ a U R, M.IsOrdinal a ∧ Js_value_d a U R ∧ M.mem U C ∧ M.mem x U ∧ M.mem y U := by
  obtain_dep ⟨a, U, R, ha, hu, hUC, hx⟩ := hx
  obtain_dep ⟨b, V, S, hb, hv, hVC, hy⟩ := hy
  rcases js_comparable_l hM ha hb hu hv with h | h
  · exact_pack ⟨b, V, S, hb, hv, hVC, h.1 x hx, hy⟩
  · exact_pack ⟨a, U, R, ha, hu, hUC, hx, h.1 y hy⟩

noncomputable def js_access_s : Delta0UnarySchema 1 where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
      (.conj (js_seen_m (.bound 5) (.bound 3) (.bound 2))
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (.mem (.bound 4) (.bound 1)))))))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (js_seen_delta_l ..) (.conj (kpair0_delta_l ..) (.mem _ _))))))

theorem js_access_sat_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (ρ : Env M 0) (x : M.Domain) :
    js_access_s.toUnarySchema.denote (ρ.push C) x ↔ Js_access_d C x := by
  let hKP := (KPi.models_iff_l.mp hM).1
  simp only [schema_eval, js_access_s, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, js_seen_sat_l hKP ρ, kpair0_sat_l hKP.1, Formula.satisfies_mem_iff]
  change (∃ a, M.mem a C ∧ ∃ p, M.mem p C ∧ ∃ U, M.mem U C ∧ ∃ R, M.mem R C ∧
    Js_seen_d ρ C a p ∧ KPair_d M p U R ∧ M.mem x U) ↔ _
  constructor
  · rintro ⟨a, _, p, _, U, hU, R, _, h, hp, hx⟩
    exact_pack ⟨a, U, R, h.1, ⟨p, h.state_l, hp⟩, hU, hx⟩
  · rintro ⟨a, U, R, ha, ⟨p, hp, hpUR⟩, hU, hx⟩
    have h := js_seen_of_in_l hKP hc ha (js_state_in_l hM hC hc ρ ha hp hpUR hU)
    exact_pack ⟨a, h.2.1, p, h.2.2.1, U, hU, R, (po_pair_bound_l hc h.2.2.1 hpUR).2, h, hpUR, hx⟩

theorem js_rep_access_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C)
    (h : Js_rep_d C) : ∀ x, M.mem x C → Js_access_d C x := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, R, ha, h⟩ := h
  rcases js_ordinal_cases_l hKP.1 ha with he | ⟨b, hb, hs⟩ | hl
  · exact fun x hx => ((js_zero_l hM he h).1 x hx).elim
  · obtain_dep ⟨U, S, hu⟩ := js_value_exists_l hM b
    exact (KP.mem_irrefl_d hKP C (rw_successor_carrier_closed_l hKP hC
      (js_value_mem_l hM ha hb hu h) (js_coherence_l hM (ha.mem hb) hu).1
      (js_successor_l hM (ha.mem hb) hs hu h))).elim
  · intro x hx
    obtain_dep ⟨b, hb, U, S, hu, hx⟩ := (js_limit_l hM hl h x).mp hx
    exact_pack ⟨b, U, S, ha.mem hb, hu, js_value_mem_l hM ha hb hu h, hx⟩

theorem js_cut_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C) (hc : M.TransitiveSet C)
    (cover : ∀ x, M.mem x C → Js_access_d C x) : Js_rep_d C := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := js_env_l C
  obtain_dep ⟨I, hi⟩ := KP.separation_exists_d hKP js_indices_s (ρ.push C) C
  have ix a : M.mem a I ↔ M.IsOrdinal a ∧ ∃ U R, Js_value_d a U R ∧ M.mem U C := by
    rw [hi a]
    change (M.mem a C ∧ js_indices_s.toUnarySchema.denote (ρ.push C) a) ↔ _
    rw [js_indices_sat_l hKP ρ]
    apply Iff.trans ?_ (js_seen_carrier_l hM hC hc ρ a)
    exact ⟨fun ⟨_, p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨h.2.1, p, h.2.2.1, h⟩⟩
  have it : M.TransitiveSet I := by
    intro a ha b hb
    obtain_dep ⟨ha, U, R, hu, hUC⟩ := (ix a).mp ha
    obtain_dep ⟨V, S, hv⟩ := js_value_exists_l hM b
    exact (ix b).mpr ⟨ha.mem hb, V, S, hv, hc U hUC V (js_value_mem_l hM ha hb hv hu)⟩
  have io := KP.ordinal_of_transitive_l hKP it (fun a ha => ((ix a).mp ha).1)
  obtain_dep ⟨V, S, hv⟩ := js_value_exists_l hM I
  have extend a (ha : M.mem a I) : ∃ b, M.mem b I ∧ M.mem a b := by
    obtain_dep ⟨ha, U, R, hu, hUC⟩ := (ix a).mp ha
    obtain_dep ⟨b, hb, hs⟩ := KP.ordinal_successor_l hKP ha
    obtain_dep ⟨W, T, hw⟩ := js_value_exists_l hM b
    exact ⟨b, (ix b).mpr ⟨hb, W, T, hw, rw_successor_carrier_closed_l hKP hC hUC
      (js_coherence_l hM ha hu).1 (js_successor_l hM ha hs hu hw)⟩, hs.predecessor_mem⟩
  have eq : C = V := by
    classical
    by_cases hn : ∃ a, M.mem a I
    · have hl : M.IsLimitOrdinal I := ⟨io, hn, extend⟩
      apply hKP.1.eq_of_same_members; intro x
      rw [js_limit_l hM hl hv x]
      constructor
      · intro hx
        obtain_dep ⟨a, U, R, ha, hu, hUC, hx⟩ := cover x hx
        exact_pack ⟨a, (ix a).mpr ⟨ha, U, R, hu, hUC⟩, U, R, hu, hx⟩
      · rintro ⟨a, ha, U, R, hu, hx⟩
        obtain_dep ⟨_, W, T, hw, hWC⟩ := (ix a).mp ha
        have he := (js_value_unique_l hM hu hw).1
        exact hc W hWC x (he ▸ hx)
    · have empty a ha := hn ⟨a, ha⟩
      apply hKP.1.eq_of_same_members; intro x
      apply iff_of_false ?_ ((js_zero_l hM empty hv).1 x)
      intro hx
      obtain_dep ⟨a, U, R, ha, hu, hUC, _⟩ := cover x hx
      exact empty a ((ix a).mpr ⟨ha, U, R, hu, hUC⟩)
  exact ⟨I, S, io, eq ▸ hv⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Access

section _merged_1_Macro
/-! # 原 J 层与有序微层的识别

先证明 rud 生成保持局部微层覆盖，再由最小闭包与规范截口识别原宏观层级。
全部索引都属于背景模型；无需外部序数算术或可容许层假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem jh_value_closed_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a)
    (h : Jh_value_d a C) : Rd_closed_d C := by
  let hKP := (KPi.models_iff_l.mp hM).1
  intro k x y z hx hy hz v hv
  obtain_dep ⟨b, hb, U, hu, Z, hs, hxZ⟩ := (jh_value_equation_l hM h x).mp hx
  have finite (L : List M.Domain) (hL : ∀ w ∈ L, M.mem w C) :
      ∃ b, M.mem b a ∧ ∃ U Z, Jh_value_d b U ∧ Jh_step_d U Z ∧ ∀ w ∈ L, M.mem w Z := by
    induction L with
    | nil => exact_pack ⟨b, hb, U, Z, hu, hs, fun _ hw => (List.not_mem_nil hw).elim⟩
    | cons w L ih =>
      obtain_dep ⟨c, hc, V, T, hv, ht, hL'⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
      obtain_dep ⟨d, hd, W, hw, Q, hq, hwQ⟩ := (jh_value_equation_l hM h w).mp (hL w (by simp))
      have choose A (hLA : M.MemberSubset T A) (hwA : M.mem w A) : ∀ t ∈ w :: L, M.mem t A :=
        fun t ht => (List.mem_cons.mp ht).elim (fun he => he ▸ hwA) (fun ht => hLA t (hL' t ht))
      rcases ha.wellOrder.linear.compare c hc d hd with he | hcd | hdc
      · have he := hKP.1.eq_of_same_members c d he; subst d
        have he := jh_value_unique_l hM hv hw; subst W
        have he := jh_step_unique_l hM ht hq; subst Q
        exact_pack ⟨c, hc, V, T, hv, ht, choose T (fun _ h => h) hwQ⟩
      · exact_pack ⟨d, hd, W, Q, hw, hq, choose Q (jh_step_le_l hM
          (jh_value_mono_l hM ((ha.mem hd).transitive c hcd) hv hw) (jh_value_mem_l hM hcd hv hw) ht hq) hwQ⟩
      · exact_pack ⟨c, hc, V, T, hv, ht, choose T (fun _ h => h) (jh_step_le_l hM
          (jh_value_mono_l hM ((ha.mem hc).transitive d hdc) hw hv) (jh_value_mem_l hM hdc hw hv) hq ht w hwQ)⟩
  obtain_dep ⟨c, hc, V, T, hv', ht, hL⟩ := finite [x, y, z] (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h <;> subst w <;> assumption)
  exact (jh_value_equation_l hM h v).mpr ⟨c, hc, V, hv', T, ht,
    (jh_step_spec_l hM ht).1 k x y z (hL x (by simp)) (hL y (by simp)) (hL z (by simp)) v hv⟩

theorem js_next_in_l (hM : M.Models KPi) {C a U R : M.Domain} (hC : Rd_closed_d C)
    (ha : M.IsOrdinal a) (hu : Js_value_d a U R) (hUC : M.mem U C) :
    ∃ b V S, M.IsOrdinal b ∧ Js_value_d b V S ∧ M.mem V C ∧ Rw_successor_d U R V S := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨b, hb, hs⟩ := KP.ordinal_successor_l hKP ha
  obtain_dep ⟨V, S, hv⟩ := js_value_exists_l hM b
  have step := js_successor_l hM ha hs hu hv
  exact_pack ⟨b, V, S, hb, hv, rw_successor_carrier_closed_l hKP hC hUC (js_coherence_l hM ha hu).1 step, step⟩

theorem js_access_rud_l (hM : M.Models KPi) {C x y z v : M.Domain} (hC : Rd_closed_d C) (k : Rd_sym)
    (hx : Js_access_d C x) (hy : Js_access_d C y) (hz : Js_access_d C z) (hv : Rd_fun_d k x y z v) : Js_access_d C v := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, U, R, ha, hu, hUC, hx, hy⟩ := js_access_pair_l hM hx hy
  obtain_dep ⟨b, V, S, hb, hw, hVC, hz⟩ := hz
  have generate a U R (ha : M.IsOrdinal a) (hu : Js_value_d a U R) (hUC : M.mem U C)
      (hx : M.mem x U) (hy : M.mem y U) (hz : M.mem z U) : Js_access_d C v := by
    obtain_dep ⟨b, V, S, hb, hw, hVC, step⟩ := js_next_in_l hM hC ha hu hUC
    obtain_dep ⟨A, hs, hd⟩ := (rw_successor_correct_l hKP (js_coherence_l hM ha hu).2.1 step).1
    exact_pack ⟨b, V, S, hb, hw, hVC, (hd v).mpr (Or.inr ⟨k, x, y, z,
      (hs x).mpr (Or.inl hx), (hs y).mpr (Or.inl hy), (hs z).mpr (Or.inl hz), hv⟩)⟩
  exact (js_comparable_l hM ha hb hu hw).elim
    (fun h => generate b V S hb hw hVC (h.1 x hx) (h.1 y hy) hz)
    (fun h => generate a U R ha hu hUC hx hy (h.1 z hz))

theorem js_hull_access_l (hM : M.Models KPi) {U C : M.Domain} (hu : Js_rep_d U) (h : Jh_step_d U C) :
    ∀ x, M.mem x C → Js_access_d C x := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, R, ha, hu⟩ := hu
  have hC := (jh_step_spec_l hM h).1
  have hc := jh_step_transitive_l hM (js_coherence_l hM ha hu).1 h
  let ρ := js_env_l C
  obtain_dep ⟨D, hd⟩ := KP.separation_exists_d hKP js_access_s (ρ.push C) C
  have dm x : M.mem x D ↔ M.mem x C ∧ Js_access_d C x :=
    (hd x).trans (and_congr_right fun _ => readₛ js_access_sat_l hM hC hc ρ x)
  have dc : Rd_closed_d D := fun k x y z hx hy hz v hv => (dm v).mpr
    ⟨hC k x y z ((dm x).mp hx).1 ((dm y).mp hy).1 ((dm z).mp hz).1 v hv,
      js_access_rud_l hM hC k ((dm x).mp hx).2 ((dm y).mp hy).2 ((dm z).mp hz).2 hv⟩
  obtain_dep ⟨b, V, S, hb, hv, hVC, step⟩ := js_next_in_l hM hC ha hu (jh_step_spec_l hM h).2.2
  obtain_dep ⟨A, hs, hdV⟩ := (rw_successor_correct_l hKP (js_coherence_l hM ha hu).2.1 step).1
  obtain_dep ⟨B, hB, h⟩ := h
  have seed : M.MemberSubset B D := by
    intro x hx
    have hxV := (hdV x).mpr (Or.inl ((hs x).mpr ((hB x).mp hx)))
    exact (dm x).mpr ⟨hc V hVC x hxV, b, V, S, hb, hv, hVC, hxV⟩
  exact fun x hx => ((dm x).mp ((rd_closure_spec_l hM h).2.2 D dc seed x hx)).2

variable (hKP : M.Models KP) in
set_predicate existing Js_rep_d / js_rep_m (C) in M using hKP, hKP.1 :=
  ⟪∃ a R, KP.ord0_sat_l(a) ∧ js_value_sat_l(a, C, R)⟫

/-- 每个原 J 层都是上述同一有序微层级的实际一层。 -/
theorem jh_order_rep_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a)
    (h : Jh_value_d a C) : Js_rep_d C := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let φ : UnarySchema 0 := { code := closedₛ (.imp (KP.ord0_m .newest)
    (.forallE (.imp (jh_value_m (.bound 1) .newest) (js_rep_m .newest)))) }
  have sat b : φ.denote (js_env_l a) b ↔ (M.IsOrdinal b → ∀ C, Jh_value_d b C → Js_rep_d C) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
      Formula.satisfies_forall_iff, jh_value_sat_l, js_rep_sat_l hKP]; rfl
  apply (sat a).mp ((KPi.models_iff_l.mp hM).2 φ (js_env_l a) ?_ a) ha C h
  intro a ih
  apply (sat a).mpr
  intro ha C h
  rcases js_ordinal_cases_l hKP.1 ha with he | ⟨b, hb, hs⟩ | hl
  · obtain_dep ⟨U, R, hu⟩ := js_value_exists_l hM a
    have eq := hKP.1.eq_of_same_members C U (fun x => iff_of_false (jh_zero_l hM he h x) ((js_zero_l hM he hu).1 x))
    exact ⟨a, R, ha, eq ▸ hu⟩
  · obtain_dep ⟨U, hu⟩ := jh_value_exists_l hM b
    exact js_cut_l hM (jh_value_closed_l hM ha h) (jh_value_transitive_l hM h)
      (js_hull_access_l hM ((sat b).mp (ih b hb) (ha.mem hb) U hu) (jh_successor_l hM (ha.mem hb) hs hu h))
  · apply js_cut_l hM (jh_value_closed_l hM ha h) (jh_value_transitive_l hM h)
    intro x hx
    obtain_dep ⟨b, hb, U, hu, hx⟩ := (jh_limit_l hM hl h x).mp hx
    obtain_dep ⟨c, R, hc, hr⟩ := (sat b).mp (ih b hb) (ha.mem hb) U hu
    exact_pack ⟨c, U, R, hc, hr, jh_value_mem_l hM hb hu h, hx⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Macro
