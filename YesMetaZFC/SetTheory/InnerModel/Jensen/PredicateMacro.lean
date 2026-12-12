import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 带谓词 Jensen 宏后继的有界判定

闭包包含起层，且每个成员都由闭包内的有限历史生成。两条条件共同刻画
最小闭包。历史的长度、图和每步验证都在候选层内取值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section
variable (h : M.Models KP)

set_predicate Ra_micro_in_d / ra_micro_in_m (A Y X Z) in M using h, h.1 :=
  ⟪∃ S ∈ Y, ∃ V ∈ Y, KP.succ0_sat_l(S, X) ∧ rd_step_sat_l(S, V) ∧ Ra_extend_d(A, S, V, Z)⟫

set_predicate Ra_prefix_d / ra_prefix_m (A X Y n F) in M using h, h.1 :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n, Y, F) ∧
    (∃ e ∈ n, (∀ t ∈ e, ⊥) ∧ rd_entry0_sat_l(e, X, F)) ∧
    ∀ i ∈ n, ∀ j ∈ n, KP.succ0_sat_l(j, i) → ∀ U ∈ Y, ∀ V ∈ Y,
      rd_entry0_sat_l(i, U, F) → rd_entry0_sat_l(j, V, F) → Ra_micro_in_d(A, Y, U, V)⟫

set_predicate Ra_macro_d / ra_macro_m (A X Y) in M using h, h.1 :=
  ⟪Formula.satisfies_isTransitive_iff(X) ∧ Formula.satisfies_isTransitive_iff(Y) ∧
    X ⊆ Y ∧ X ∈ Y ∧ rd_closed_sat_l(Y) ∧
    (∀ x ∈ Y, ∃ y ∈ Y, Ra_cut_d(A, x, y)) ∧
    ∀ t ∈ Y, ∃ n ∈ Y, ∃ F ∈ Y, Ra_prefix_d(A, X, Y, n, F) ∧
      ∃ i ∈ n, ∃ U ∈ Y, rd_entry0_sat_l(i, U, F) ∧ t ∈ U⟫

end

private theorem ra_micro_in_delta_l {n} (A Y X Z : Term n) : (ra_micro_in_m A Y X Z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.conj (rd_step_delta_l ..) (ra_extend_delta_l ..))))

theorem ra_prefix_delta_l {n} (A X Y i F : Term n) : (ra_prefix_m A X Y i F).IsDelta0 := by
  refine .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..)
    (.conj (.existsMem _ (.conj (.forallMem _ .falsum) (rd_entry0_delta_l ..))) ?_))
  refine .forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) ?_))
  exact .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (ra_micro_in_delta_l ..))))

theorem ra_macro_delta_l {n} (A X Y : Term n) : (ra_macro_m A X Y).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (Formula.isTransitive_delta0 _)
    (.conj (.atom _ _ _) (.conj (.mem _ _) (.conj (rd_step_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (ra_cut_delta_l ..)))
        (.forallMem _ (.existsMem _ (.existsMem _ (.conj (ra_prefix_delta_l ..)
          (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))))))))

private theorem ra_micro_inside_l (h : M.Models KP) {A Y U V : M.Domain}
    (hc : Ra_closed_d A Y) (hu : M.mem U Y) (ht : M.TransitiveSet U) (hv : Ra_micro_d A U V) :
    Ra_micro_in_d A Y U V := by
  obtain_dep ⟨S, W, hs, hw, hv⟩ := hv
  have hi := rd_succ_closed_l h hc.1 hu hs
  exact ⟨S, hi, W, rd_step_closed_l h hc.1 hi (ra_succ_trans_l h.1 ht hs) hw, hs, hw, hv⟩

theorem ra_finite_agree_l (Z : M.Models ZF) {ω A X Y n F P G : M.Domain} (hw : M.IsOmega ω)
    (hn : KP.N0_d n) (hf : Fn0_d n Y F)
    (first : ∃ e, (∀ t, ¬ M.mem t e) ∧ Rd_entry_d e X F)
    (next : ∀ i, M.mem i n → ∀ j, M.mem j n → M.SuccessorOf j i →
      ∀ U, M.mem U Y → ∀ V, M.mem V Y → Rd_entry_d i U F → Rd_entry_d j V F → Ra_micro_d A U V)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω P)
    (zero : ∀ e, (∀ t, ¬ M.mem t e) → Rd_entry_d e X G)
    (step : ∀ i j U V, M.SuccessorOf j i → Rd_entry_d i U G → Rd_entry_d j V G → Ra_micro_d A U V) :
    ∀ i V, Rd_entry_d i V F → Rd_entry_d i V G := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have fn := fn0_function_l h hf
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => G), fun _ => X⟩
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (rd_entry0_m (.bound 1) .newest (.bound 3))) }
  have sat i : φ.denote ρ i ↔ ∀ V, Rd_entry_d i V F → Rd_entry_d i V G := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l h.1]; rfl
  intro i V hi
  apply (sat i).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ i) V hi
  intro j ih
  apply (sat j).mpr
  intro V hv
  have hj := fn.input_mem_of_pairMember hv
  rcases (hn.mem_l hj).2.1 with he | ⟨i, hi, hs⟩
  · obtain_dep ⟨e, he', hX⟩ := first
    have eq := h.1.eq_of_empty_l he' he; subst e
    exact fn.1.2 j X V hX hv ▸ zero j he
  · have hin := hn.1 j hj i hi
    obtain_dep ⟨U, huY, hu⟩ := fn.2.2 i hin
    have huG := (sat i).mp (ih i hi) U hu
    obtain_dep ⟨W, _, hW⟩ := hg.2.2 j (KPi.n0_in_inductive_l K hw.1 (hn.mem_l hj))
    have eq := ra_micro_unique_l h (step i j U W hs huG hW)
      (next i hin j hj hs U huY V (fn.output_mem_of_pairMember hv) hu hv)
    exact eq ▸ hW

/-- 有界验证同时给出封闭性与最小性。 -/
theorem ra_macro_iff_l (Z : M.Models ZF) {A X Y : M.Domain} :
    Ra_macro_d A X Y ↔ M.TransitiveSet X ∧ Ja_step_d A X Y := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l h
  obtain_dep ⟨ω, hw, nw⟩ := KPi.exists_omega_l K
  constructor
  · rintro ⟨tx, ty, hXY, hx, hc, cuts, reach⟩
    have closed : Ra_closed_d A Y := ⟨hc, fun x hx y hy => by
      obtain_dep ⟨z, hz, hc⟩ := cuts x hx
      exact ra_cut_unique_l h.1 hc hy ▸ hz⟩
    obtain ⟨W, hw'⟩ := ja_step_exists_l K A X
    obtain_dep ⟨P, G, hg, zero, succ, _, _, hW⟩ := ja_step_finite_l Z hw tx hw'
    have eq : W = Y := h.1.eq_of_same_members W Y (fun t => ⟨ja_step_le_l K hXY hx closed hw' t, fun ht => by
      obtain_dep ⟨n, _, F, _, hf, i, _, U, _, hi, ht⟩ := reach t ht
      obtain_dep ⟨e, _, he, hX⟩ := hf.2.2.1
      refine (hW t).mpr ⟨i, U, ra_finite_agree_l Z hw hf.1 hf.2.1 ⟨e, he, hX⟩ ?_ hg zero succ i U hi, ht⟩
      intro i hi j hj hs U hu V hv ei ej
      obtain_dep ⟨S, _, T, _, hS, hT, hcut⟩ := hf.2.2.2 i hi j hj hs U hu V hv ei ej
      exact ⟨S, T, hS, hT, hcut⟩⟩)
    exact ⟨tx, eq ▸ hw'⟩
  · rintro ⟨tx, hy⟩
    obtain_dep ⟨P, G, hg, zero, succ, inside, localHist, union⟩ := ja_step_finite_l Z hw tx hy
    have closed := ja_step_spec_l K hy
    have ty := ja_step_trans_l K tx hy
    refine ⟨tx, ty, closed.2.1, closed.2.2, closed.1.1, fun x hx => ?_, fun t ht => ?_⟩
    · obtain ⟨y, hy⟩ := ra_cut_exists_l h A x
      exact ⟨y, closed.1.2 x hx y hy, hy⟩
    · obtain_dep ⟨i, U, hi, htU⟩ := (union t).mp ht
      have iω := hg.input_mem_of_pairMember hi
      obtain_dep ⟨n, hn, hnω⟩ := hw.1.2 i iω
      obtain_dep ⟨hnY, F, hFY, hf⟩ := localHist n hnω
      have fn := (fn0_of_function_l h (hf.isSetFunctionFromTo hg ((hw.isOrdinal h).transitive n hnω))).retarget_l
        (fun i V hi => (inside i V ((hf.2 i V).mp hi).2).1)
      obtain_dep ⟨e, he, heω⟩ := hw.1.1
      have en : M.mem e n := by
        rcases KP.ordinal_trichotomy_l h (Structure.IsOrdinal.of_no_members he) ((hw.isOrdinal h).mem iω) with eq | h | h
        · exact eq ▸ hn.predecessor_mem
        · exact (hn e).mpr (Or.inl h)
        · exact (he i h).elim
      refine ⟨n, hnY, F, hFY, ⟨(nw n).mp hnω, fn, ⟨e, en, he, (hf.2 e X).mpr ⟨en, zero e he⟩⟩,
        fun i _ j _ hj U hu V _ hU hV => ra_micro_inside_l h closed.1 hu
          (inside i U ((hf.2 i U).mp hU).2).2 (succ i j U V hj ((hf.2 i U).mp hU).2 ((hf.2 j V).mp hV).2)⟩,
        i, hn.predecessor_mem, U, (inside i U hi).1, (hf.2 i U).mpr ⟨hn.predecessor_mem, hi⟩, htU⟩

/-- 公式参数只需候选层上的谓词迹。 -/
theorem ra_macro_trace_l (Z : M.Models ZF) {A D X Y : M.Domain} (hd : Ra_cut_d A Y D) :
    Ra_macro_d D X Y ↔ M.TransitiveSet X ∧ Ja_step_d A X Y := by
  let K := ZF.models_kpi_l Z
  have read x (hx : M.mem x Y) : M.mem x D ↔ M.mem x A :=
    ((ra_cut_iff_l.mp hd) x).trans (and_iff_right hx)
  rw [ra_macro_iff_l Z]
  refine and_congr_right (fun ht => ⟨fun h => ja_step_congr_l K h ?_, fun h => ja_step_congr_l K h ?_⟩)
  · exact fun x hx t ht' => read t (ja_step_trans_l K ht h x hx t ht')
  · exact fun x hx t ht' => (read t (ja_step_trans_l K ht h x hx t ht')).symm

/-- 有界判定把宏后继的闭包条件和有限生成条件一起沿初等嵌入搬运。 -/
theorem spred_macro_image_l (Z : M.Models ZF) {ω C A D B j X U Y V : M.Domain}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω C A D B j) (hc : M.TransitiveSet C) (hd : M.TransitiveSet D)
    (closed : Ra_closed_d A C) (hx : M.PairMember I X U j) (hy : M.PairMember I Y V j) :
    (M.TransitiveSet X ∧ Ja_step_d A X Y) ↔ M.TransitiveSet U ∧ Ja_step_d B U V := by
  let h := ZF.modelsKP Z
  have fn : M.IsSetFunctionFromTo I j C D := by
    obtain_dep ⟨c, R, d, S, _, _, map⟩ := ed
    exact map.1.1
  have hYC := fn.input_mem_of_pairMember hy
  obtain ⟨E, he⟩ := ra_cut_exists_l h A Y
  obtain_dep ⟨F, _, hEF⟩ := fn.2.2 E (closed.2 Y hYC E he)
  have hf := (spred_cut_image_l I Z hw ed hc hd hy hEF).mp he
  let row (y x a : M.Domain) : Env M 3 := ⟨Fin.cases y (Fin.cases x (fun _ => a)), fun _ => y⟩
  let p : Formula 1 3 := ra_macro_m (.bound 2) (.bound 1) .newest
  have read (y x a : M.Domain) : Formula.satisfies (row y x a) p ↔ Ra_macro_d a x y := by
    balance [ra_macro_sat_l, row]
  exact (ra_macro_trace_l Z he).symm.trans ((read Y X E).symm.trans
    ((spred_delta_l I Z hw ed hc hd p (ra_macro_m_freeClosed _ _ _ rfl rfl rfl) (ra_macro_delta_l ..)
      (row Y X E) (row V U F) (Fin.cases hy (Fin.cases hx (fun _ => hEF)))).trans
      ((read V U F).trans (ra_macro_trace_l Z hf))))

end YesMetaZFC.SetTheory.InnerModel
