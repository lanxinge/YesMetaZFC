import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStandardParameter
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite

/-! # 第一投影上的 Σ₁ 主码

主码保存以标准参数为默认值、以投影以下的有限序数列作实参的 Σ₁ 真值。
自然数同时编号公式和被替换的变量槽。把该编号和其余实参作为截面指标，
即可由一次 rudimentary 运算取出由原公式定义的序数子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 第一投影以下包含全部内部自然数。任何更低的序数截面只含内部有限子集。 -/
theorem ja_pr1_omega_l (Z : M.Models ZF) {ω A α c C ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) :
    M.MemberSubset ω ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  rcases KP.ordinal_trichotomy_l k hρ.1 (hw.isOrdinal k) with eq | lt | lt
  · exact fun x hx => eq.symm ▸ hx
  · obtain_dep ⟨D, no, a, n, F, r, b, s, u, i, ha, bw, hs, uC, iw, spec⟩ := hρ.2.1
    have hfin : Finite_d I ω ρ := ⟨ρ, lt, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
    have sub : M.MemberSubset D ρ := fun x hx => ((spec x).mp hx).1
    obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
    have inC x (hx : M.mem x D) := ja_natural_mem_l Z hC uC
      ((nat x).mp ((hw'.eq_l Z.1 hw).symm ▸ hw.transitive k ρ lt x (sub x hx)))
    exact (no (rd_finite_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1 uC
      (ZF.finite_subset_l I Z hfin sub) inC)).elim
  · exact hρ.1.transitive ω lt

/-- 后继截面的新子集若只多出最高位，仍可由低一截面的子集在原层内恢复。 -/
theorem ja_pr1_limit_l (Z : M.Models ZF) {ω A α c C ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) : M.IsLimitOrdinal ρ := by
  let k := ZF.modelsKP Z
  rcases hρ.1.classify k.1 with empty | ⟨β, ob, hs⟩ | lim
  · obtain_dep ⟨e, _, ew⟩ := hw.1.1
    exact (empty e (ja_pr1_omega_l Z hw oa hC hρ e ew)).elim
  · obtain_dep ⟨D, no, a, n, F, r, b, s, u, i, ha, bw, fs, uC, iw, spec⟩ := hρ.2.1
    obtain_dep ⟨E, eC, es⟩ := hρ.separation_l Z hs.predecessor_mem ha bw fs uC iw
    have low x : M.mem x E ↔ M.mem x D ∧ M.mem x β := (es x).trans
      ⟨fun ⟨hx, ht⟩ => ⟨(spec x).mpr ⟨hρ.1.transitive β hs.predecessor_mem x hx, ht⟩, hx⟩,
        fun ⟨hd, hx⟩ => ⟨hx, ((spec x).mp hd).2⟩⟩
    have split x (hx : M.mem x D) : M.mem x E ∨ x = β :=
      ((hs x).mp ((spec x).mp hx).1).imp (fun lt => (low x).mpr ⟨hx, lt⟩) (k.1.eq_of_same_members x β)
    by_cases bd : M.mem β D
    · obtain_dep ⟨G, gC, gh⟩ := rd_insert_closed_l k (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1 eC
        (sub β hs.predecessor_mem)
      have eq := Z.1.eq_of_same_members G D fun x => (gh x).trans
        ⟨fun h => h.elim (fun h => ((low x).mp h).1) (fun e => e.symm ▸ bd), split x⟩
      exact (no (eq ▸ gC)).elim
    · have eq := Z.1.eq_of_same_members E D fun x =>
        ⟨fun h => ((low x).mp h).1, fun hx => (split x hx).elim id (fun e => (bd (e ▸ hx)).elim)⟩
      exact (no (eq ▸ eC)).elim
  · exact lim

variable (k : M.Models KP) in
set_predicate Ra_mc_true_d / ra_mc_true_m (ω c C ρ p j s x) in M using k, (kp_pair_l k) :=
  ⟪x ∈ ρ ∧ (∃ b ∈ ω, Formula.satisfies_isFunctionFromTo_iff(s, b, ρ)) ∧
    ∃ z i a n F r, i ∈ ω ∧ Oc_pair_d(z, i, j) ∧ Sc_num_d(ω, a, z) ∧
      Ss1_formula_d(ω, a, n, F, r) ∧ Ssk_wit_d(ω, c, C, p, a, i, s, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_mc_row_d / ra_mc_row_m (ω c C ρ p q) in M using k, (kp_pair_l k) :=
  ⟪∃ x t j s, kpair_sat_l(q, x, t) ∧ kpair_sat_l(t, j, s) ∧ Ra_mc_true_d(ω, c, C, ρ, p, j, s, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_mc_d / ra_mc_m (ω c C ρ p Q) in M using k, k.1 :=
  ⟪∀ q, q ∈ Q ↔ Ra_mc_row_d(ω, c, C, ρ, p, q)⟫

/-- 主码是原背景中由真实内部公式及内部有限赋值定义的集合。 -/
theorem ra_mc_exists_l (Z : M.Models ZF) {ω c C ρ p : M.Domain} (hw : M.IsOmega ω) :
    ∃ Q, Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw ρ
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I ω S
  obtain_dep ⟨T, hT⟩ := ZF.exists_cartesianProduct Z I ρ P
  let φ : UnarySchema 5 := { code := closedₛ ra_mc_row_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let σ : Env M 5 := ⟨fun i => [p, ρ, C, c, ω].get i, fun _ => C⟩
  have sat q : φ.denote σ q ↔ Ra_mc_row_d k ω c C ρ p q := by
    simp only [φ, schema_read, ra_mc_row_sat_l k Z.1]; rfl
  obtain_dep ⟨Q, hQ⟩ := ZF.separation_exists_d Z φ σ T
  refine ⟨Q, fun q => ((hQ q).trans (and_congr_right fun _ => sat q)).trans ⟨And.right, ?_⟩⟩
  intro h
  have row := h
  obtain_dep ⟨x, t, j, s, tag, key, hx, hs, z, i, a, n, F, r, iw, idx, num, ha, ht⟩ := row
  have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
  exact ⟨(hT q).mpr ⟨x, hx, t, (hP t).mpr ⟨j, jw, s, (hS s).mpr hs, key⟩, tag⟩, h⟩

theorem Ra_mc_d.unique_l (k : M.Models KP) {ω c C ρ p Q T : M.Domain}
    (h : Ra_mc_d k ω c C ρ p Q) (g : Ra_mc_d k ω c C ρ p T) : Q = T :=
  k.1.eq_of_same_members Q T fun q => (h q).trans (g q).symm

/-- 每个合法编号的截面精确恢复原内部 Σ₁ 式的真值。 -/
theorem Ra_mc_d.section_l (Z : M.Models ZF) {ω c C ρ p Q t j s b a n F r i z x : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q)
    (key : KPair_d M t j s) (bw : M.mem b ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ)
    (iw : M.mem i ω) (idx : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) z i j)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) :
    Rd_entry_d x t Q ↔ M.mem x ρ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  constructor
  · rintro ⟨q, tag, hq⟩
    obtain_dep ⟨y, t', j', s', tag', key', hx, _, z', i', a', _, _, _, _, idx', num', _, ht⟩ := (h q).mp hq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M key' key
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I Z idx' idx
    obtain rfl := sc_num_injective_l I Z hw num' num
    exact ⟨hx, ht⟩
  · rintro ⟨hx, ht⟩
    obtain_dep ⟨q, tag⟩ := I.total x t
    exact ⟨q, tag, (h q).mpr ⟨x, t, j, s, tag, key, hx, ⟨b, bw, hs⟩, z, i, a, n, F, r, iw, idx, num, ha, ht⟩⟩

/-- 如果主码属于原层，则每个由有限投影实参定义的截面都属于原层。 -/
theorem Ra_mc_d.subset_mem_l (Z : M.Models ZF) {ω A α c C ρ p Q b s a n F r i D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (pC : M.mem p C)
    (sub : M.MemberSubset ρ C) (h : Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q) (qC : M.mem Q C)
    (bw : M.mem b ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ)
    (iw : M.mem i ω) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (spec : ∀ x, M.mem x D ↔ M.mem x ρ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s x) :
    M.mem D C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1
  obtain_dep ⟨z, num⟩ := sc_num_exists_l I Z hw ha.1
  have zw := sc_num_natural_l I Z hw num
  obtain_dep ⟨j, idx⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k z zw) (hw.members_areOrdinals k i iw)
  have jw := oc_pair_natural_l I Z hw zw iw idx
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have jC := ja_natural_mem_l Z hC pC ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
  have sC := rd_finite_seq_mem_l Z hw cl pC bw (hs.mono_target_l I sub)
  obtain_dep ⟨t, key⟩ := I.total j s
  have tC := cl .opair j s j jC sC jC t (rd_opair_value_l Z.1 key)
  exact cl .fiber Q t Q qC tC qC D (fun x => (spec x).trans (h.section_l Z hw key bw hs iw idx num ha).symm)

theorem Ra_p1_d.master_l (Z : M.Models ZF) {ω A α c C ρ p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (h : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) :
    ∃ Q, Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q ∧ ¬ M.mem Q C := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨Q, hQ⟩ := ra_mc_exists_l Z (c := c) (C := C) (ρ := ρ) (p := p) hw
  refine ⟨Q, hQ, fun qC => ?_⟩
  obtain_dep ⟨_, _, D, no, pC, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := h.2.1
  have empty := Structure.IsSequenceOfLength.empty I he
  have hs : M.IsSetFunctionFromTo I e e ρ := ⟨empty.2.1, empty.2.2, fun b hb => (he b hb).elim⟩
  exact no (hQ.subset_mem_l Z hw oa hC pC sub qC ew hs iw ha spec)

end YesMetaZFC.SetTheory.InnerModel
