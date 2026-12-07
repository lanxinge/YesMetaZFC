import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.Definability
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Ord.OrderType

section _merged_0_Decode
/-! # 规范码名合法性、解码及求值的 Σ₁ 接口 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def pn_decode_s : S1_binary 0 where
  -- V 是语法证书，W 是 rud 闭包证书；其余变量都是它们在共同集合界内的数据。
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <| Formula.existsMem (.bound 5) <|
        .conj (rd_triple0_m (.bound 8) (.bound 5) (.bound 4) (.bound 7)) <|
          .conj (KP.ord0_m (.bound 5)) <| .conj (KP.n0_m (.bound 4)) <|
            .conj (.disj (.mem (.bound 3) (.bound 4)) (Formula.extensionalEq (.bound 3) (.bound 4))) <|
              .conj (ps_rank_s.matrix_m Fin.elim0 (.bound 3) (.bound 7) .newest) <|
                .conj (rd_closure_s.matrix_m Fin.elim0 (.bound 5) (.bound 2) (.bound 1)) (.mem (.bound 7) (.bound 2))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rd_triple0_delta_l ..) (.conj (KP.ord0_delta_l _) (.conj (KP.n0_delta_l _)
        (.conj (.disj (.mem _ _) (.atom _ _ _)) (.conj (ps_rank_s.matrix.delta0.bind_l _)
          (.conj (rd_closure_s.matrix.delta0.bind_l _) (.mem _ _)))))))))))) }

theorem pn_decode_sat_l (hKP : M.Models KP) (ρ : Env M 0) (v c : M.Domain) :
    pn_decode_s.schema.denote ρ v c ↔ ∃ a h, Pn_name_d v a h c := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pn_decode_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_triple0_sat_l hKP.1,
    KP.ord0_sat_l hKP, KP.n0_sat_l hKP.1, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hKP.1, po_matrix_env_l ps_rank_s ρ, po_matrix_env_l rd_closure_s ρ]
  change (∃ T a, M.mem a T ∧ ∃ h, M.mem h T ∧ ∃ n, M.mem n T ∧ ∃ C, M.mem C T ∧ ∃ W, M.mem W T ∧
    ∃ V, M.mem V T ∧ Rd_triple_d v a h c ∧ M.IsOrdinal a ∧ KP.N0_d h ∧ (M.mem n h ∨ n = h) ∧
      ps_rank_s.matrix_binary.toBinarySchema.denote (ρ.push n) c V ∧
        rd_closure_s.matrix_binary.toBinarySchema.denote (ρ.push a) C W ∧ M.mem c C) ↔ _
  constructor
  · rintro ⟨T, a, _, h, _, n, _, C, _, W, _, V, _, hv, ha, hh, hn, hs, hC, hc⟩
    exact_pack ⟨a, h, hv, ha, hh, ⟨n, hn, (ps_rank_sat_l hKP ρ n c).mp ((ps_rank_s.sat_l ρ n c).mpr ⟨V, hs⟩)⟩,
      C, (rd_closure_sat_l hKP.1 ρ a C).mp ((rd_closure_s.sat_l ρ a C).mpr ⟨W, hC⟩), hc⟩
  · rintro ⟨a, h, hv, ha, hh, ⟨n, hn, hs⟩, C, hC, hc⟩
    obtain_dep ⟨V, hs⟩ := (ps_rank_s.sat_l ρ n c).mp ((ps_rank_sat_l hKP ρ n c).mpr hs)
    obtain_dep ⟨W, hC⟩ := (rd_closure_s.sat_l ρ a C).mp ((rd_closure_sat_l hKP.1 ρ a C).mpr hC)
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [a, h, n, C, W, V]
    exact_pack ⟨T, a, (ht a (by simp)).2, h, (ht h (by simp)).2, n, (ht n (by simp)).2,
      C, (ht C (by simp)).2, W, (ht W (by simp)).2, V, (ht V (by simp)).2, hv, ha, hh, hn, hs, hC, hc⟩

private theorem pn_decode_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (v c : Term n) :
    Formula.satisfies ρ (binary_pred_m pn_decode_s.schema Fin.elim0 v c) ↔
      ∃ a h, Pn_name_d (v.eval ρ) a h (c.eval ρ) := by
  rw [binary_pred_sat_l, pn_decode_sat_l hKP]

set_predicate Pn_valid_code_d / pn_valid_m (v) in M satisfies pn_valid_read_l :=
  ⟪∃ c, pn_decode_formula_l(v, c)⟫

theorem pn_valid_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (v : Term n) :
    Formula.satisfies ρ (pn_valid_m v) ↔ Pn_valid_d (v.eval ρ) := by
  rw [pn_valid_read_l hKP, Pn_valid_code_d, Pn_valid_d]
  exact ⟨fun ⟨c, a, h, hn⟩ => ⟨a, h, c, hn⟩, fun ⟨a, h, c, hn⟩ => ⟨c, a, h, hn⟩⟩

noncomputable def pn_eval_s : S1_binary 0 := pn_decode_s.comp pc_eval_s
theorem pn_eval_sat_l (hKP : M.Models KP) (ρ : Env M 0) (v x : M.Domain) :
    pn_eval_s.schema.denote ρ v x ↔ Pn_eval_d v x := by
  rw [pn_eval_s, S1_binary.comp_sat_l hKP]
  simp only [pn_decode_sat_l hKP, pc_eval_sat_l hKP, Pn_eval_d]
  exact ⟨fun ⟨c, ⟨a, h, hv⟩, hx⟩ => ⟨a, h, c, hv, hx⟩, fun ⟨a, h, c, hv, hx⟩ => ⟨c, ⟨a, h, hv⟩, hx⟩⟩

/-- 给定一个合法名字，其所有合法前驱都有统一的模型内集合界。 -/
theorem pn_initial_bound_l (hM : M.Models KPi) {w : M.Domain} (hw : Pn_valid_d w) :
    ∃ B, ∀ v, Pn_valid_d v → Pn_lt_d v w → M.mem v B := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, h, c, hw, ha, hh, hc, C, hC, hcC⟩ := hw
  obtain_dep ⟨S, hs⟩ := KP.exists_successor hKP a
  obtain ⟨ω, hω⟩ := omega0_exists_l hM
  obtain_dep ⟨B, hB⟩ := rd_triples_exists_l hKP S ω C
  refine ⟨B, fun v ⟨b, n, d, hv, _, hn, _, D, hD, hdD⟩ hlt => ?_⟩
  have hb : M.mem b a ∨ b = a := ((pn_lt_iff_l hv hw).mp hlt).elim Or.inl (fun h => Or.inr h.1)
  have sub : M.MemberSubset b a := fun x hx => hb.elim (fun hb => ha.transitive b hb x hx) (fun hb => hb ▸ hx)
  have hbS : M.mem b S := (hs b).mpr (hb.imp_right (fun (he : b = a) => he ▸ (fun _ => Iff.rfl)))
  exact (hB v).mpr ⟨b, hbS, n, KPi.n0_in_inductive_l hM hω.1 hn, d, rd_closure_mono_l hM sub hD hC d hdD, hv⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Decode

section _merged_1_Table
/-! # 规范码序在集合上的完整关系表

合法码名集合的笛卡尔积上，正反 Σ₁ 证书互补，故 KP 的 Δ₁ 分离产生实际
比较表。它满足仓库已有的集合编码良序接口。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def pn_pair_s (φ : S1_binary 0) : Delta0BinarySchema 1 where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 2) <| Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 2) <|
    .conj (kpair0_m (.bound 4) (.bound 2) (.bound 1)) (φ.matrix_m Fin.elim0 (.bound 2) (.bound 1) .newest)
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.matrix.delta0.bind_l _))))

theorem pn_pair_sat_l (hKP : M.Models KP) (φ : S1_binary 0) (ρ : Env M 1) (p : M.Domain) :
    (∃ T, (pn_pair_s φ).toBinarySchema.denote ρ p T) ↔
      ∃ v, M.mem v (ρ.bound 0) ∧ ∃ w, M.mem w (ρ.bound 0) ∧ KPair_d M p v w ∧ φ.schema.denote (jh_env_l p) v w := by
  simp only [schema_read, pn_pair_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    kpair0_sat_l hKP.1, po_matrix_env_l φ (jh_env_l p)]
  change (∃ T v, M.mem v (ρ.bound 0) ∧ ∃ w, M.mem w (ρ.bound 0) ∧ ∃ W, M.mem W T ∧
    KPair_d M p v w ∧ φ.matrix_binary.toBinarySchema.denote ((jh_env_l p).push v) w W) ↔ _
  constructor
  · rintro ⟨T, v, hv, w, hw, W, _, hp, hφ⟩
    exact_pack ⟨v, hv, w, hw, hp, (φ.sat_l (jh_env_l p) v w).mpr ⟨W, hφ⟩⟩
  · rintro ⟨v, hv, w, hw, hp, hφ⟩
    obtain ⟨W, hφ⟩ := (φ.sat_l (jh_env_l p) v w).mp hφ
    obtain_dep ⟨T, ht⟩ := KP.exists_pair hKP W W
    exact_pack ⟨T, v, hv, w, hw, W, (ht W).mpr (Or.inl rfl), hp, hφ⟩

theorem pn_pair_at_l (hKP : M.Models KP) (φ : S1_binary 0) (ρ : Env M 1) {p v w : M.Domain}
    (hv : M.mem v (ρ.bound 0)) (hw : M.mem w (ρ.bound 0)) (hp : KPair_d M p v w) :
    (∃ T, (pn_pair_s φ).toBinarySchema.denote ρ p T) ↔ φ.schema.denote (jh_env_l p) v w := by
  rw [pn_pair_sat_l hKP]
  refine ⟨?_, fun h => ⟨v, hv, w, hw, hp, h⟩⟩
  rintro ⟨x, _, y, _, he, h⟩
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M he hp
  exact h

noncomputable def Pn_table_d (X R : M.Domain) : Prop :=
  ∀ p, M.mem p R ↔ ∃ v, M.mem v X ∧ ∃ w, M.mem w X ∧ KPair_d M p v w ∧ Pn_lt_d v w

theorem pn_table_exists_l (hM : M.Models KPi) {X : M.Domain} (hv : ∀ v, M.mem v X → Pn_valid_d v) :
    ∃ R, Pn_table_d X R := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := (jh_env_l X).push X
  obtain_dep ⟨P, hp⟩ := KP.kprod_exists_l hKP X X
  obtain ⟨R, hr⟩ := KP.d1_separation_l hKP (pn_pair_s pn_lt_s) (pn_pair_s pn_not_lt_s) ρ P (by
    intro p hpP
    obtain_dep ⟨v, hvX, w, hwX, hpair⟩ := (hp p).mp hpP
    rw [pn_pair_at_l hKP pn_lt_s ρ hvX hwX hpair, pn_pair_at_l hKP pn_not_lt_s ρ hvX hwX hpair]
    exact pn_delta1_l hM (hv v hvX) (hv w hwX) (jh_env_l p))
  refine ⟨R, fun p => ?_⟩
  rw [hr p, pn_pair_sat_l hKP pn_lt_s]
  simp only [pn_lt_sat_l hKP]
  exact ⟨And.right, fun h => ⟨h.elim (fun v hv => hv.2.elim (fun w hw => (hp p).mpr ⟨v, hv.1, w, hw.1, hw.2.1⟩)), h⟩⟩

theorem Pn_table_d.entry_l (hKP : M.Models KP) {X R v w : M.Domain} (hr : Pn_table_d X R) :
    Rd_entry_d v w R ↔ M.mem v X ∧ M.mem w X ∧ Pn_lt_d v w := by
  constructor
  · rintro ⟨p, hp, hpR⟩
    obtain_dep ⟨x, hx, y, hy, he, h⟩ := (hr p).mp hpR
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M he hp
    exact ⟨hx, hy, h⟩
  · rintro ⟨hv, hw, h⟩
    obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total v w
    exact ⟨p, hp, (hr p).mpr ⟨v, hv, w, hw, hp, h⟩⟩

theorem pn_table_unique_l (hE : Extensional M) {X R S : M.Domain} (hr : Pn_table_d X R) (hs : Pn_table_d X S) : R = S :=
  hE.eq_of_same_members R S (fun p => (hr p).trans (hs p).symm)

theorem Pn_table_d.wellorder_l (hM : M.Models KPi) {X R : M.Domain} (hv : ∀ v, M.mem v X → Pn_valid_d v)
    (hr : Pn_table_d X R) : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp hM).1) R X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have entry v w : M.PairMember (kp_pair_l hKP) v w R ↔ M.mem v X ∧ M.mem w X ∧ Pn_lt_d v w := hr.entry_l hKP
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain_dep ⟨v, _, w, _, hp, _⟩ := (hr p).mp hp
    exact ⟨v, w, hp⟩
  · intro v hvX h
    exact pn_irrefl_l hM (hv v hvX) ((entry v v).mp h).2.2
  · intro u hu v hvX w hw h g
    exact (entry u w).mpr ⟨hu, hw, pn_trans_l hM (hv u hu) (hv v hvX) (hv w hw)
      ((entry u v).mp h).2.2 ((entry v w).mp g).2.2⟩
  · intro v hvX w hwX
    rcases pn_compare_l hM (hv v hvX) (hv w hwX) with he | he | he
    · exact Or.inl (he ▸ (fun _ => Iff.rfl))
    · exact Or.inr (Or.inl ((entry v w).mpr ⟨hvX, hwX, he⟩))
    · exact Or.inr (Or.inr ((entry w v).mpr ⟨hwX, hvX, he⟩))
  · intro Y hy hn
    obtain_dep ⟨v, hvY, hm⟩ := pn_min_l hM (fun v hvY => hv v (hy v hvY)) hn
    exact ⟨v, hvY, fun w hwY => (hm w hwY).elim (fun he => Or.inl (he ▸ (fun _ => Iff.rfl)))
      (fun he => Or.inr ((entry v w).mpr ⟨hy v hvY, hy w hwY, he⟩))⟩

/-- 自动构造指定合法码族上的规范良序表，同时返回已有的集合良序实例。 -/
theorem pn_order_table_l (hM : M.Models KPi) {X : M.Domain} (hv : ∀ v, M.mem v X → Pn_valid_d v) :
    ∃ R, Pn_table_d X R ∧ M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp hM).1) R X := by
  obtain_dep ⟨R, hr⟩ := pn_table_exists_l hM hv
  exact ⟨R, hr, hr.wellorder_l hM hv⟩

/-- 在指定的合法码族中，构造某个合法名字的精确前段。 -/
theorem pn_initial_in_l (hM : M.Models KPi) {X w : M.Domain}
    (hx : ∀ v, M.mem v X → Pn_valid_d v) (hw : Pn_valid_d w) :
    ∃ I, ∀ v, M.mem v I ↔ M.mem v X ∧ Pn_lt_d v w := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨U, hu⟩ := KP.exists_insert hKP X w
  obtain_dep ⟨R, hr⟩ := pn_table_exists_l hM (X := U)
    (fun v hv => ((hu v).mp hv).elim (hx v) (fun he => he.symm ▸ hw))
  let ρ := ((jh_env_l R).push w).push R
  let φ : Delta0UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 2) (.bound 1), delta0 := deltaₛ rd_entry0_delta_l .. }
  obtain_dep ⟨I, hi⟩ := KP.separation_exists_d hKP φ ρ X
  refine ⟨I, fun v => (hi v).trans ?_⟩
  apply and_congr_right
  intro hv
  have sat : φ.denote ρ v ↔ Rd_entry_d v w R := readₛ rd_entry0_sat_l hKP.1 _ _ _ _
  rw [sat, hr.entry_l hKP]
  exact ⟨fun h => h.2.2, fun h => ⟨(hu v).mpr (Or.inl hv), (hu w).mpr (Or.inr rfl), h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Table
