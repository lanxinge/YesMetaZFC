import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGrowth
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend
import YesMetaZFC.Model.SetTheory.Internal.Theory

/-! # 微后继的内部有限迭代与 Jensen 宏后继

使用背景模型自己的 ω。每个有限阶段是宏后继的一个成员，所有有限阶段的并
恰为宏后继。初始集以上的迭代不借用外部标准自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private noncomputable def ra_finite_op_s : BinarySchema 2 := {
  code := closedₛ .disj
    (.conj (Formula.isZeroLengthSequence kpair_convention_l (.bound 1)) (Formula.extensionalEq .newest (.bound 2)))
    (.disj (.existsE (.conj (Formula.isSuccessorLengthSequenceWithLast kpair_convention_l (.bound 2) .newest)
      (ra_micro_m (.bound 4) .newest (.bound 1))))
      (Formula.isLimitLengthSequenceWithUnion kpair_convention_l (.bound 1) .newest)) }

private theorem ra_finite_run_l (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) (A X : M.Domain) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ P F, M.IsSetFunctionFromTo I F ω P ∧
      (∀ e, (∀ t, ¬ M.mem t e) → Rd_entry_d e X F) ∧
      ∀ i j U V, M.SuccessorOf j i → Rd_entry_d i U F → Rd_entry_d j V F → Ra_micro_d A U V := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => A), fun _ => X⟩
  have read F Y : ra_finite_op_s.denote ρ F Y ↔
      M.IsZeroSuccessorLimitStep I (fun y => y = X) (Ra_micro_d A) F Y := by
    simp only [schema_eval, ra_finite_op_s, Structure.IsZeroSuccessorLimitStep,
      Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_isZeroLengthSequence_iff I h.1, Formula.satisfies_extensionalEq_iff_eq h.1,
      Formula.satisfies_isSuccessorLengthSequenceWithLast_iff I h.1, ra_micro_sat_l h,
      Formula.satisfies_isLimitLengthSequenceWithUnion_iff I h.1]; rfl
  have total := ZF.zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences Z I (fun y => y = X)
    (Ra_micro_d A) ⟨X, rfl, fun _ e => e⟩ (fun U => by
      obtain ⟨V, hv⟩ := ra_micro_exists_l h A U
      exact ⟨V, hv, fun _ hy => ra_micro_unique_l h hy hv⟩)
  have op : M.IsClassFunctionOnTransfiniteSequences I (ra_finite_op_s.denote ρ) := by
    intro s hs
    obtain_dep ⟨Y, hy, uniq⟩ := total s hs
    exact ⟨Y, (read s Y).mpr hy, fun W hw => uniq W ((read s W).mp hw)⟩
  obtain_dep ⟨F, hf⟩ := ZF.recursiveSequence_exists Z I ρ ra_finite_op_s op (hw.isOrdinal h)
  obtain ⟨P, hp⟩ := ZF.exists_range_of_setFunction Z I hf.1.2.1 hf.1.2.2
  have fn : M.IsSetFunctionFromTo I F ω P := ⟨hf.1.2.1, hf.1.2.2, fun i hi => by
    obtain ⟨x, hx⟩ := (hf.1.2.2 i).mp hi
    exact ⟨x, (hp x).mpr ⟨i, hx⟩, hx⟩⟩
  refine ⟨P, F, fn, ?_, ?_⟩
  · intro e he
    obtain_dep ⟨e', he', heω⟩ := hw.1.1
    have ee := h.1.eq_of_same_members e' e (fun t => iff_of_false (he' t) (he t)); subst e'
    obtain ⟨y, hy⟩ := (hf.1.2.2 e).mp heω
    obtain_dep ⟨s, hs, hop⟩ := hf.2 e heω y hy
    have h0 : M.IsZeroLengthSequence I s := ⟨e, hf.1.restriction heω hs, he⟩
    rcases (read s y).mp hop with hz | ⟨v, hv, _⟩ | hl
    · exact hz.2 ▸ hy
    · exact (h0.not_successorLength h.1 hv).elim
    · exact (h0.not_limitLength h.1 hl).elim
  · intro i j U V hij hi hj
    have hjω := fn.input_mem_of_pairMember hj
    obtain_dep ⟨s, hs, hop⟩ := hf.2 j hjω V hj
    have prev : M.IsSuccessorLengthSequenceWithLast I s U := ⟨i, (hw.isOrdinal h).mem (fn.input_mem_of_pairMember hi),
      j, hij, hf.1.restriction hjω hs, (hs.2 i U).mpr ⟨hij.predecessor_mem, hi⟩⟩
    rcases (read s V).mp hop with hz | ⟨v, hv, hV⟩ | hl
    · exact (hz.1.not_successorLength h.1 prev).elim
    · exact hv.last_eq h.1 prev ▸ hV
    · exact (prev.not_limitLength h.1 hl).elim

/-- 逐行追加有序对，有限限制图与其长度始终属于同一 rudimentary 闭包。 -/
private theorem ra_finite_prefix_l (Z : M.Models ZF) {ω C P F x : M.Domain} (hw : M.IsOmega ω)
    (hc : Rd_closed_d C) (hx : M.mem x C) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F ω P)
    (range : ∀ i y, Rd_entry_d i y F → M.mem y C) :
    ∀ i, M.mem i ω → M.mem i C ∧ ∃ G, M.mem G C ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F i := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => F), fun _ => x⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 1))
      (Formula.existsMem (.bound 1) (Formula.isRestriction kpair_convention_l .newest (.bound 3) (.bound 1))) }
  have sat i : φ.denote ρ i ↔ M.mem i C ∧ ∃ G, M.mem G C ∧ M.IsRestrictionOf I G F i := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff, Formula.satisfies_isRestriction_iff I]; rfl
  apply hw.induction (fun i => M.mem i C ∧ ∃ G, M.mem G C ∧ M.IsRestrictionOf I G F i)
  · obtain ⟨S, hs⟩ := ZF.separation_exists_d Z φ ρ ω
    exact ⟨S, fun i => (hs i).trans (and_congr_right fun _ => sat i)⟩
  · intro e he
    obtain_dep ⟨G, hg, hd⟩ := hc.exists_l h .diff hx hx hx
    have empty t (ht : M.mem t G) : False := ((hd t).mp ht).2 ((hd t).mp ht).1
    have eq := h.1.eq_of_same_members G e (fun t => iff_of_false (empty t) (he t))
    exact ⟨eq ▸ hg, G, hg, (fun t ht => (empty t ht).elim), fun i y =>
      iff_of_false (fun ⟨t, _, ht⟩ => empty t ht) (fun h => he i h.1)⟩
  · intro i hi ih j hj
    obtain_dep ⟨G, hGC, hg⟩ := ih.2
    obtain_dep ⟨y, _, hiy⟩ := hf.2.2 i hi
    obtain ⟨p, hp⟩ := I.total i y
    have hpC := hc .opair i y i ih.1 (range i y hiy) ih.1 p (rd_opair_value_l h.1 hp)
    obtain_dep ⟨H, hHC, hH⟩ := rd_insert_closed_l h hc hGC hpC
    refine ⟨rd_succ_closed_l h hc ih.1 hj, H, hHC, fun t ht => ?_, fun a b => ?_⟩
    · rcases (hH t).mp ht with hG | rfl
      · exact hg.1 t hG
      · exact ⟨i, y, hp⟩
    · change Rd_entry_d a b H ↔ M.mem a j ∧ Rd_entry_d a b F
      have entry : Rd_entry_d a b G ↔ M.mem a i ∧ Rd_entry_d a b F := hg.2 a b
      rw [rd_entry_insert_l hH hp a b, entry]
      constructor
      · rintro (⟨ha, he⟩ | ⟨rfl, rfl⟩)
        · exact ⟨(hj a).mpr (Or.inl ha), he⟩
        · exact ⟨hj.predecessor_mem, hiy⟩
      · rintro ⟨ha, he⟩
        rcases (hj a).mp ha with ha | eq
        · exact Or.inl ⟨ha, he⟩
        · have eq' := h.1.eq_of_same_members a i eq; subst a
          exact Or.inr ⟨rfl, hf.1.2 i b y he hiy⟩

/-- 每个取值在原闭包中的内部有限序列，作为完整函数图也属于该闭包。 -/
theorem rd_finite_seq_mem_l (Z : M.Models ZF) {ω C x n f : M.Domain} (hw : M.IsOmega ω)
    (cl : Rd_closed_d C) (hx : M.mem x C) (hn : M.mem n ω)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f n C) : M.mem f C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨F, hF, fn⟩ := Internal.senv_fill_exists_l I Z hf hx
  obtain_dep ⟨_, G, hG, res⟩ := ra_finite_prefix_l Z hw cl hx fn
    (fun _ _ h => fn.output_mem_of_pairMember h) n hn
  have eq : G = f := res.1.eq_of_pairMember_iff Z.1 hf.1.1 fun i y => by
    refine (res.2 i y).trans ⟨?_, ?_⟩
    · rintro ⟨hi, h⟩
      rcases ((hF.2 i y).mp h).2 with h | h
      · exact h.2
      · exact (h.1 hi).elim
    · intro h
      have hi := hf.input_mem_of_pairMember h
      exact ⟨hi, (hF.2 i y).mpr ⟨hw.transitive k n hn i hi, .inl ⟨hi, h⟩⟩⟩
  exact eq ▸ hG

/-- Jensen 宏后继是有限步的并，且每一步本身已在宏后继内。 -/
theorem ja_step_finite_l (Z : M.Models ZF) {ω A X Y : M.Domain} (hw : M.IsOmega ω)
    (hx : M.TransitiveSet X) (hy : Ja_step_d A X Y) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ P F, M.IsSetFunctionFromTo I F ω P ∧
      (∀ e, (∀ t, ¬ M.mem t e) → Rd_entry_d e X F) ∧
      (∀ i j U V, M.SuccessorOf j i → Rd_entry_d i U F → Rd_entry_d j V F → Ra_micro_d A U V) ∧
      (∀ i U, Rd_entry_d i U F → M.mem U Y ∧ M.TransitiveSet U) ∧
      (∀ i, M.mem i ω → M.mem i Y ∧ ∃ G, M.mem G Y ∧ M.IsRestrictionOf I G F i) ∧
      ∀ t, M.mem t Y ↔ ∃ i U, Rd_entry_d i U F ∧ M.mem t U := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l h
  have spec := ja_step_spec_l K hy
  have ht := ja_step_trans_l K hx hy
  obtain_dep ⟨P, F, hf, zero, succ⟩ := ra_finite_run_l Z hw A X
  have inside i U (hi : Rd_entry_d i U F) : M.mem U Y ∧ M.TransitiveSet U := by
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => Y), fun _ => X⟩
    let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
      (.conj (.mem .newest (.bound 3)) (Formula.isTransitive .newest))) }
    have sat b : φ.denote ρ b ↔ ∀ V, Rd_entry_d b V F → M.mem V Y ∧ M.TransitiveSet V := by
      simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        rd_entry0_sat_l h.1, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_isTransitive_iff]; rfl
    apply hw.induction (fun b => ∀ V, Rd_entry_d b V F → M.mem V Y ∧ M.TransitiveSet V) ?_ ?_ ?_
      i (hf.input_mem_of_pairMember hi) U hi
    · obtain ⟨S, hs⟩ := ZF.separation_exists_d Z φ ρ ω
      exact ⟨S, fun b => (hs b).trans (and_congr_right fun _ => sat b)⟩
    · intro e he V hv
      have eq := hf.1.2 e X V (zero e he) hv
      exact eq ▸ ⟨spec.2.2, hx⟩
    · intro b hb ih c hbc V hv
      obtain_dep ⟨U, _, hu⟩ := hf.2.2 b hb
      obtain ⟨hUY, htU⟩ := ih U hu
      have step := succ b c U V hbc hu hv
      exact ⟨ra_micro_closed_l h spec.1 hUY htU step, ra_micro_trans_l h htU step⟩
  obtain ⟨R, hr⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  obtain ⟨W, hW⟩ := KP.exists_union h R
  have union t : M.mem t W ↔ ∃ i U, Rd_entry_d i U F ∧ M.mem t U :=
    (hW t).trans ⟨fun ⟨U, hu, ht⟩ => ((hr U).mp hu).imp (fun _ hi => ⟨U, hi, ht⟩),
      fun ⟨i, U, hi, ht⟩ => ⟨U, (hr U).mpr ⟨i, hi⟩, ht⟩⟩
  have inc := ZF.cc_increasing_of_successor_l I Z hw hf (fun i j U V h hU hV =>
    (ra_micro_spec_l (ZF.modelsKP Z) (succ i j U V h hU hV)).1)
  have merge {i j U V : M.Domain} (hi : Rd_entry_d i U F) (hj : Rd_entry_d j V F) :
      ∃ k T, Rd_entry_d k T F ∧ M.MemberSubset U T ∧ M.MemberSubset V T := by
    have oi := (hw.isOrdinal h).mem (hf.input_mem_of_pairMember hi)
    have oj := (hw.isOrdinal h).mem (hf.input_mem_of_pairMember hj)
    rcases KP.ordinal_trichotomy_l h oi oj with rfl | hij | hji
    · have eq := hf.1.2 i U V hi hj; subst V
      exact ⟨i, U, hi, fun _ h => h, fun _ h => h⟩
    · exact ⟨j, V, hj, inc i j U V hij hi hj, fun _ h => h⟩
    · exact ⟨i, U, hi, fun _ h => h, inc j i V U hji hj hi⟩
  have advance {i U : M.Domain} (hi : Rd_entry_d i U F) :
      ∃ j V S, Rd_entry_d j V F ∧ M.SuccessorOf S U ∧ Ra_step_d A S V := by
    obtain_dep ⟨j, hj, hjω⟩ := hw.1.2 i (hf.input_mem_of_pairMember hi)
    obtain_dep ⟨V, _, hV⟩ := hf.2.2 j hjω
    obtain_dep ⟨S, hs, ht⟩ := (ra_micro_iff_l h).mp (succ i j U V hj hi hV)
    exact ⟨j, V, S, hV, hs, ht⟩
  have closed : Ra_closed_d A W := by
    constructor
    · intro k a b c ha hb hc t hv
      obtain_dep ⟨i, U, hi, ha⟩ := (union a).mp ha
      obtain_dep ⟨j, V, hj, hb⟩ := (union b).mp hb
      obtain_dep ⟨l, D, hl, hc⟩ := (union c).mp hc
      obtain_dep ⟨m, E, hm, hUE, hVE⟩ := merge hi hj
      obtain_dep ⟨r, T, hr, hET, hDT⟩ := merge hm hl
      obtain_dep ⟨s, B, S, hs, hS, hB⟩ := advance hr
      have into x (h : M.mem x T) : M.mem x S := (hS x).mpr (Or.inl h)
      exact (union t).mpr ⟨s, B, hs, (hB t).mpr (Or.inr (Or.inl ⟨k, a, b, c,
        into a (hET a (hUE a ha)), into b (hET b (hVE b hb)), into c (hDT c hc), hv⟩))⟩
    · intro a ha b hb
      obtain_dep ⟨i, U, hi, ha⟩ := (union a).mp ha
      obtain_dep ⟨j, V, S, hj, hs, hv⟩ := advance hi
      exact (union b).mpr ⟨j, V, hj, (hv b).mpr (Or.inr (Or.inr ⟨a, (hs a).mpr (Or.inl ha), hb⟩))⟩
  obtain_dep ⟨e, he, _⟩ := hw.1.1
  have incX : M.MemberSubset X W := fun t ht => (union t).mpr ⟨e, X, zero e he, ht⟩
  obtain_dep ⟨j, V, S, hj, hs, hv⟩ := advance (zero e he)
  have XW : M.mem X W := (union X).mpr ⟨j, V, hj, (hv X).mpr (Or.inl hs.predecessor_mem)⟩
  have localHist := ra_finite_prefix_l Z hw spec.1.1 spec.2.2 hf (fun i U hi => (inside i U hi).1)
  refine ⟨P, F, hf, zero, succ, inside, localHist, fun t => ?_⟩
  exact ⟨fun ht => (union t).mp (ja_step_le_l K incX XW closed hy t ht),
    fun ⟨i, U, hi, hu⟩ => ht U (inside i U hi).1 t hu⟩

/-- 非空相对 Jensen 层包含全部内部自然数。 -/
theorem ja_natural_mem_l (Z : M.Models ZF) {A a C t n : M.Domain} (hx : Ja_value_d A a C)
    (ht : M.mem t C) (hn : KP.N0_d n) : M.mem n C := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨ω, hw, nat⟩ := KPi.exists_omega_l K
  obtain_dep ⟨b, hb, U, hu, V, hv, _⟩ := (ja_value_equation_l K hx t).mp ht
  obtain_dep ⟨_, _, _, _, _, _, loc, _⟩ := ja_step_finite_l Z hw (ja_value_trans_l K hu) hv
  exact (ja_value_equation_l K hx n).mpr ⟨b, hb, U, hu, V, hv, (loc n ((nat n).mpr hn)).1⟩

end YesMetaZFC.SetTheory.InnerModel
