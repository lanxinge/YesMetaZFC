import YesMetaZFC.SetTheory.InnerModel.Order.Coherence
import YesMetaZFC.SetTheory.InnerModel.Order.OperatorWitness
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalCover

section _merged_0_Equations
/-! # 有序微层级的零、后继与极限方程 -/

namespace YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

theorem js_zero_l (hM : M.Models KPi) {a U R : M.Domain} (ha : ∀ b, ¬ M.mem b a) (h : Js_value_d a U R) :
    (∀ x, ¬ M.mem x U) ∧ (∀ p, ¬ M.mem p R) := by
  obtain_dep ⟨Y, hu, hr, hy⟩ := js_value_equation_l hM h
  have empty A S (h : Rd_entry_d A S Y) : False := ((hy A S).mp h).elim fun b hb => ha b hb.1
  exact ⟨fun x hx => ((rp_union_entry_l hu x).mp hx).elim fun A h => h.elim fun S h => empty A S h.1,
    fun p hp => ((rp_union_entry_l hr p).mp hp).elim fun A h => h.elim fun S h => empty A S h.1⟩

theorem js_successor_l (hM : M.Models KPi) {a b U R V S : M.Domain} (ha : M.IsOrdinal a)
    (hs : M.SuccessorOf b a) (hU : Js_value_d a U R) (hV : Js_value_d b V S) : Rw_successor_d U R V S := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have hi := js_coherence_l hM ha hU
  obtain_dep ⟨A, Q, hw⟩ := rw_successor_exists_l hKP U R
  have he := (rw_successor_correct_l hKP hi.2.1 hw).2.2
  obtain_dep ⟨Y, hv, hr, hy⟩ := js_value_equation_l hM hV
  have bound B T (h : Rd_entry_d B T Y) : Rw_bound_d B T := by
    obtain_dep ⟨_, _, _, _, _, h⟩ := (hy B T).mp h
    exact rw_successor_bounded_l h
  have top B T (h : Rd_entry_d B T Y) : Rw_end_d B T A Q := by
    obtain_dep ⟨c, hc, D, F, hd, h⟩ := (hy B T).mp h
    rcases (hs c).mp hc with hc | hc
    · exact rw_end_trans_l (hi.2.2 c hc D F B T hd h) he
    · have hc := hKP.1.eq_of_same_members c a hc; subst c
      obtain ⟨rfl, rfl⟩ := js_value_unique_l hM hd hU
      obtain ⟨rfl, rfl⟩ := rw_successor_unique_l hKP.1 h hw
      exact rw_end_refl_l (fun _ _ h => (rw_successor_bounded_l hw).entry_l h)
  obtain ⟨rfl, rfl⟩ := rw_join_top_l hKP.1 hv hr bound ((hy A Q).mpr ⟨a, hs.predecessor_mem, U, R, hU, hw⟩) top
  exact hw

theorem js_limit_l (hM : M.Models KPi) {a U R : M.Domain} (ha : M.IsLimitOrdinal a) (h : Js_value_d a U R) (x : M.Domain) :
    M.mem x U ↔ ∃ b, M.mem b a ∧ ∃ V S, Js_value_d b V S ∧ M.mem x V := by
  constructor
  · intro hx
    obtain_dep ⟨Y, hu, _, hy⟩ := js_value_equation_l hM h
    obtain_dep ⟨A, Q, hA, hxA⟩ := (rp_union_entry_l hu x).mp hx
    obtain_dep ⟨b, hb, V, S, hv, hw⟩ := (hy A Q).mp hA
    obtain_dep ⟨c, hc, hbc⟩ := ha.2.2 b hb
    obtain_dep ⟨W, T, ht⟩ := js_value_exists_l hM c
    exact_pack ⟨c, hc, W, T, ht, ((js_coherence_l hM (ha.1.mem hc) ht).2.2 b hbc V S A Q hv hw).1 x hxA⟩
  · rintro ⟨b, hb, V, S, hv, hx⟩
    exact (js_end_l hM ha.1 hb hv h).1 x hx

theorem js_limit_order_l (hM : M.Models KPi) {a U R : M.Domain} (ha : M.IsLimitOrdinal a) (h : Js_value_d a U R) (p : M.Domain) :
    M.mem p R ↔ ∃ b, M.mem b a ∧ ∃ V S, Js_value_d b V S ∧ M.mem p S := by
  let hE := (KPi.models_iff_l.mp hM).1.1
  constructor
  · intro hp
    obtain_dep ⟨Y, _, hr, hy⟩ := js_value_equation_l hM h
    obtain_dep ⟨A, Q, hA, hpQ⟩ := (rp_union_entry_l hr p).mp hp
    obtain_dep ⟨b, hb, V, S, hv, hw⟩ := (hy A Q).mp hA
    obtain_dep ⟨c, hc, hbc⟩ := ha.2.2 b hb
    obtain_dep ⟨W, T, ht⟩ := js_value_exists_l hM c
    exact_pack ⟨c, hc, W, T, ht, ((js_coherence_l hM (ha.1.mem hc) ht).2.2 b hbc V S A Q hv hw).relation_subset_l hE
      (rw_successor_bounded_l hw) p hpQ⟩
  · rintro ⟨b, hb, V, S, hv, hp⟩
    exact (js_end_l hM ha.1 hb hv h).relation_subset_l hE (js_value_bounded_l hM hv) p hp

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Equations

section _merged_1_Limit
/-! # 微层级极限层的 rud 封闭性

有限多个参数先放进同一个较早层，再取一次微后继。极限索引保证该后继仍被
当前层容纳；这里不要求极限层满足收集或可容许性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

theorem js_finite_stage_l (hM : M.Models KPi) {a U R : M.Domain} (ha : M.IsLimitOrdinal a)
    (hU : Js_value_d a U R) (L : List M.Domain) (hL : ∀ x ∈ L, M.mem x U) :
    ∃ b, M.mem b a ∧ ∃ V S, Js_value_d b V S ∧ ∀ x ∈ L, M.mem x V := by
  let hE := (KPi.models_iff_l.mp hM).1.1
  induction L with
  | nil =>
    obtain_dep ⟨b, hb⟩ := ha.2.1
    obtain_dep ⟨V, S, hv⟩ := js_value_exists_l hM b
    exact_pack ⟨b, hb, V, S, hv, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x L ih =>
    obtain_dep ⟨b, hb, V, S, hv, hL'⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    obtain_dep ⟨c, hc, W, T, hw, hxW⟩ := (js_limit_l hM ha hU x).mp (hL x (List.mem_cons_self ..))
    rcases ha.1.wellOrder.linear.compare b hb c hc with he | hbc | hcb
    · have he := hE.eq_of_same_members b c he; subst c
      obtain ⟨rfl, rfl⟩ := js_value_unique_l hM hv hw
      exact_pack ⟨b, hb, _, _, hv, fun y hy => (List.mem_cons.mp hy).elim (fun he => he ▸ hxW) (hL' y)⟩
    · have inc := (js_end_l hM (ha.1.mem hc) hbc hv hw).1
      exact_pack ⟨c, hc, W, T, hw, fun y hy => (List.mem_cons.mp hy).elim (fun he => he ▸ hxW) (fun hy => inc y (hL' y hy))⟩
    · have hxV := (js_end_l hM (ha.1.mem hb) hcb hw hv).1 x hxW
      exact_pack ⟨b, hb, V, S, hv, fun y hy => (List.mem_cons.mp hy).elim (fun he => he ▸ hxV) (hL' y)⟩

theorem js_limit_closed_l (hM : M.Models KPi) {a U R : M.Domain} (ha : M.IsLimitOrdinal a)
    (hU : Js_value_d a U R) : Rd_closed_d U := by
  let hKP := (KPi.models_iff_l.mp hM).1
  intro k x y z hx hy hz t ht
  obtain_dep ⟨b, hb, V, S, hv, hV⟩ := js_finite_stage_l hM ha hU [x, y, z] (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw.elim (fun h => h ▸ hx) (fun h => h.elim (fun h => h ▸ hy) (fun h => h ▸ hz)))
  obtain_dep ⟨c, hc, hbc⟩ := ha.2.2 b hb
  obtain_dep ⟨W, T, hw⟩ := js_value_exists_l hM c
  obtain_dep ⟨B, Q, h⟩ := rw_successor_exists_l hKP V S
  obtain_dep ⟨A, haV, haB⟩ := (rw_successor_correct_l hKP (js_coherence_l hM (ha.1.mem hb) hv).2.1 h).1
  have input w hw : M.mem w A := (haV w).mpr (Or.inl (hV w hw))
  have htB := (haB t).mpr (Or.inr ⟨k, x, y, z, input x (by simp), input y (by simp), input z (by simp), ht⟩)
  exact (js_end_l hM ha.1 hc hw hU).1 t
    (((js_coherence_l hM (ha.1.mem hc) hw).2.2 b hbc V S B Q hv h).1 t htB)

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Limit

section _merged_2_History
/-! # 从真实层级证书读取精确短历史

限制图只含当前索引之前的全部状态；其条目由既有递归唯一性识别。
限制图和当前算子的见证均留在原证书的传递界内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem js_witness_prefix_l (hM : M.Models KPi) (ρ : Env M 0) {a p T : M.Domain}
    (h : (rc_value_s rw_op_s).matrix.toUnarySchema.denote ((ρ.push a).push p) T) :
    ∃ G, M.mem G T ∧ ∃ w, M.mem w T ∧ Fn0_d a T G ∧
      (∀ b q, Rd_entry_d b q G ↔ M.mem b a ∧ Js_state_d b q) ∧
      rw_op_s.matrix.toUnarySchema.denote ((ρ.push G).push p) w := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨A, F, hf, ha, hap⟩ := (rc_matrix_sat_l hKP.1 rw_op_s ρ a p T).mp h
  obtain_dep ⟨G, hGT, hg, hs⟩ := hf.step a ha
  obtain_dep ⟨w, hwT, hw⟩ := hs p (hf.function.bound_l hap).2 hap
  have res := res0_restriction_l hKP hf.function hg
  have value b q : Rc_value_d rw_op_s ρ b q ↔ Js_state_d b q :=
    (rc_value_sat_l hKP.1 ..).symm.trans (js_state_env_l ρ b q)
  have fn : Fn0_d a T G := by
    refine ⟨hg.2.1, fun b hb => ?_, fun b hb q hq r hr hqr hrr => ?_⟩
    · obtain_dep ⟨q, hq, he⟩ := hf.function.2.1 b (hf.hereditary a ha b hb)
      exact ⟨q, hq, (res.2 b q).mpr ⟨hb, he⟩⟩
    · exact hf.function.2.2 b (hf.hereditary a ha b hb) q hq r hr ((res.2 b q).mp hqr).2 ((res.2 b r).mp hrr).2
  refine_pack ⟨G, hGT, w, hwT, fn, fun b q => (res.2 b q).trans ?_, hw⟩
  constructor
  · exact fun ⟨hb, hq⟩ => ⟨hb, (value b q).mp (hf.value_l hq)⟩
  · rintro ⟨hb, hq⟩
    obtain_dep ⟨r, _, hr⟩ := hf.function.2.1 b (hf.hereditary a ha b hb)
    have he := js_state_unique_l hM ((value b r).mp (hf.value_l hr)) hq
    exact ⟨hb, he ▸ hr⟩

theorem js_prefix_op_l (hM : M.Models KPi) (ρ : Env M 0) {a p F B : M.Domain}
    (hp : Js_state_d a p) (hf : Fn0_d a B F)
    (he : ∀ b q, Rd_entry_d b q F ↔ M.mem b a ∧ Js_state_d b q) : rw_op_s.schema.denote ρ F p := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨G, hg, hop, hG⟩ := rc_value_equation_l hM rw_op_s ρ (rw_op_unique_l hKP ρ)
    ((rc_value_sat_l hKP.1 ..).mp ((js_state_env_l ρ a p).mpr hp))
  have eq : F = G := Structure.IsSetRelation.eq_of_pairMember_iff hKP.1 (fn0_function_l hKP hf).1.1 hg (by
    intro b q
    exact (he b q).trans ((hG b q).trans (and_congr_right fun _ =>
      (rc_value_sat_l hKP.1 ..).symm.trans (js_state_env_l ρ b q))).symm)
  exact eq.symm ▸ hop

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_History
