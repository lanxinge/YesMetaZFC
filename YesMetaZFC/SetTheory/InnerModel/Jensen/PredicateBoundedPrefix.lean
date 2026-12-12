import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 有限生成证书的共同传递界

先在背景 ZF 中对有限前缀逐行收集普通 rud 扩张的确定数据，再用内部
递增链的有限截取把全部计算放到同一个微层。整个传递界仍属于宏后继。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_prefix_congr_l (h : M.Models KP) {A B X T n F : M.Domain} (ht : M.TransitiveSet T)
    (same : ∀ t, M.mem t T → (M.mem t A ↔ M.mem t B)) :
    Ra_prefix_d A X T n F ↔ Ra_prefix_d B X T n F := by
  have move (A B : M.Domain) (same : ∀ t, M.mem t T → (M.mem t A ↔ M.mem t B))
      (hf : Ra_prefix_d A X T n F) : Ra_prefix_d B X T n F := by
    refine ⟨hf.1, hf.2.1, hf.2.2.1, fun i hi j hj hs U hu V hv hU hV => ?_⟩
    obtain_dep ⟨S, hS, W, hW, hs', hw, step⟩ := hf.2.2.2 i hi j hj hs U hu V hv hU hV
    exact ⟨S, hS, W, hW, hs', hw, (ra_extend_congr_l h (fun x hx t ht' =>
      same t (ht x (ht S hS x hx) t ht'))).mp step⟩
  exact ⟨move A B same, move B A (fun t ht => (same t ht).symm)⟩

section
variable (h : M.Models KP)

private set_predicate Ra_row_witness_d / ra_row_witness_m (F i q) in M using h, h.1 :=
  ⟪∃ U S V, rd_entry0_sat_l(i, U, F) ∧ KP.succ0_sat_l(S, U) ∧ rd_step_sat_l(S, V) ∧ rd_triple0_sat_l(q, U, S, V)⟫

end

/-- 一个宏后继中的任意元素都有共同微层界下的有限生成证书。 -/
theorem ra_prefix_enclosed_l (Z : M.Models ZF) {ω A X Y t : M.Domain} (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (hy : Ja_step_d A X Y) (ht : M.mem t Y) :
    ∃ n F T, M.mem n Y ∧ M.mem F Y ∧ M.mem T Y ∧ M.TransitiveSet T ∧ M.mem X T ∧
      Ra_prefix_d A X T n F ∧ ∃ i, M.mem i n ∧ ∃ U, M.mem U T ∧ Rd_entry_d i U F ∧
        M.TransitiveSet U ∧ M.mem t U := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l h
  have closed := (ja_step_spec_l K hy).1.1
  obtain_dep ⟨Q, G, hg, zero, succ, inside, loc, union⟩ := ja_step_finite_l Z hw tx hy
  obtain_dep ⟨i, U, ei, htU⟩ := (union t).mp ht
  have iω := hg.input_mem_of_pairMember ei
  obtain_dep ⟨n, hn, hnω⟩ := hw.1.2 i iω
  obtain_dep ⟨hnY, F, hFY, hf⟩ := loc n hnω
  have fn := hf.isSetFunctionFromTo hg ((hw.isOrdinal h).transitive n hnω)
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => X⟩
  let φ : BinarySchema 1 := { code := closedₛ ra_row_witness_m (.bound 2) (.bound 1) .newest }
  have sat j p : φ.denote ρ j p ↔ Ra_row_witness_d F j p := by
    simp only [schema_eval, φ, ra_row_witness_sat_l h]; rfl
  have inY {j p : M.Domain} (hp : Ra_row_witness_d F j p) : M.mem p Y := by
    obtain_dep ⟨U, S, V, hU, hs, hv, hpair⟩ := hp
    obtain ⟨hUY, htU⟩ := inside j U ((hf.2 j U).mp hU).2
    have hSY := rd_succ_closed_l h closed hUY hs
    have hVY := rd_step_closed_l h closed hSY (ra_succ_trans_l h.1 htU hs) hv
    balance [closed .triple, rd_triple_value_l, h.1]
  obtain_dep ⟨W, hW, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := n) (target := Y)
    (fun j hj => by
      obtain_dep ⟨U, _, hu⟩ := fn.2.2 j hj
      obtain ⟨S, hs⟩ := KP.exists_insert h U U
      have ss : M.SuccessorOf S U := fun t => (hs t).trans (or_congr_right
        ⟨fun e => e ▸ (fun _ => Iff.rfl), h.1.eq_of_same_members _ _⟩)
      obtain ⟨V, hv⟩ := rd_step_exists_l h S
      obtain ⟨r, hr⟩ := I.total S V
      obtain ⟨p, hp⟩ := I.total U r
      exact ⟨p, (sat j p).mpr ⟨U, S, V, hu, ss, hv, r, hr, hp⟩⟩)
    (fun j _ p q hp hq => by
      obtain_dep ⟨U, S, V, hu, hs, hv, hp⟩ := (sat j p).mp hp
      obtain_dep ⟨U', S', V', hu', hs', hv', hq⟩ := (sat j q).mp hq
      have e := fn.1.2 j U U' hu hu'; subst U'
      have e := Structure.SuccessorOf.eq h.1 hs hs'; subst S'
      have e := rd_step_unique_l h.1 hv hv'; subst V'
      exact rd_fun_unique_l h.1 (rd_triple_value_l h.1 hp) (rd_triple_value_l h.1 hq))
    (fun j p _ hp => inY ((sat j p).mp hp))
  have inc := ZF.cc_increasing_of_successor_l I Z hw hg (fun i j U V h hU hV =>
    (ra_micro_spec_l (ZF.modelsKP Z) (succ i j U V h hU hV)).1)
  obtain_dep ⟨l, T, hT, hWT⟩ := ZF.cc_fseq_bound_l I Z hw hg inc union hnω hW
  have tT := (inside l T hT).2
  have row {j V : M.Domain} (hv : Rd_entry_d j V F) : M.mem V T ∧ ∃ S, M.mem S T ∧ ∃ V', M.mem V' T ∧
      M.SuccessorOf S V ∧ Rd_step_d S V' := by
    have hj := fn.input_mem_of_pairMember hv
    obtain_dep ⟨p, hpT, ep⟩ := hWT.2.2 j hj
    obtain_dep ⟨V', S, D, hv', hs, hd, q, hq, hp⟩ := (sat j p).mp ((spec j p).mp ep).2
    have e := fn.1.2 j V' V hv' hv; subst V'
    have bounds := po_pair_bound_l tT hpT hp
    have sq := po_pair_bound_l tT bounds.2 hq
    exact ⟨bounds.1, S, sq.1, D, sq.2, hs, hd⟩
  have fn' := (fn0_of_function_l h fn).retarget_l (fun _ _ hv => (row hv).1)
  obtain_dep ⟨e, he, _⟩ := hw.1.1
  have en : M.mem e n := by
    rcases KP.ordinal_trichotomy_l h (Structure.IsOrdinal.of_no_members he) ((hw.isOrdinal h).mem iω) with eq | hi | hi
    · exact eq ▸ hn.predecessor_mem
    · exact (hn e).mpr (Or.inl hi)
    · exact (he i hi).elim
  have eX := (hf.2 e X).mpr ⟨en, zero e he⟩
  obtain_dep ⟨ω', hw', nat⟩ := KPi.exists_omega_l K
  have eq := h.1.eq_of_same_members ω ω' (fun t => ⟨hw.2 ω' hw'.1 t, hw'.2 ω hw.1 t⟩)
  have eiF := (hf.2 i U).mpr ⟨hn.predecessor_mem, ei⟩
  refine ⟨n, F, T, hnY, hFY, (inside l T hT).1, tT, (row eX).1,
    ⟨(nat n).mp (eq ▸ hnω), fn', ⟨e, en, he, eX⟩, fun a _ b _ hs U _ V _ hU hV => ?_⟩,
    i, hn.predecessor_mem, U, (row eiF).1, eiF, (inside i U ei).2, htU⟩
  obtain_dep ⟨_, S, hST, W, hWT, hS, hW⟩ := row hU
  obtain_dep ⟨S', W', hs', hw', hstep⟩ := succ a b U V hs ((hf.2 a U).mp hU).2 ((hf.2 b V).mp hV).2
  have e := Structure.SuccessorOf.eq h.1 hs' hS; subst S'
  have e := rd_step_unique_l h.1 hw' hW; subst W'
  exact ⟨S, hST, W, hWT, hS, hW, hstep⟩

end YesMetaZFC.SetTheory.InnerModel
