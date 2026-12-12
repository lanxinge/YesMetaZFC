import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeShape
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeParameters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 从实际推导提取编号行表

先枚举行与序数叶，再将规则号及引用打包为自然数。每行取最小的合法
指令码，靠分离与序数最小元形成原模型内的图。原推导的行仍是核验见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_si_instr_d / ra_si_instr_m (T F R L m ω i z) in M using k.1, (kp_pair_l k) :=
  ⟪∃ h ∈ T, ∃ c ∈ T, ∃ x ∈ T, Ra_si_row_d(F, R, i, h, c, x) ∧
    ∃ q ∈ ω, ∃ a ∈ ω, ∃ b ∈ ω, ∃ d ∈ ω,
      Oc_quad_d(q, a, b, d, z) ∧ Ra_si_rule_d(T, F, R, L, m, h, c, q, a, b, d)⟫

variable (k : M.Models KP) in
private set_predicate Ra_si_least_d / ra_si_least_m (T F R L m ω i z) in M using k :=
  ⟪z ∈ ω ∧ Ra_si_instr_d(T, F, R, L, m, ω, i, z) ∧ ∀ b ∈ z, ¬ Ra_si_instr_d(T, F, R, L, m, ω, i, b)⟫

private theorem ra_si_instr_exists_l (Z : M.Models ZF) {ω A n m P T F R L i : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (cert : Ra_pc_cert_d A F T) (r : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) R n F)
    (s : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L m P)
    (leaf : Ra_pc_leaves_d T F P) (hi : M.mem i n) :
    ∃ z, M.mem z ω ∧ Ra_si_instr_d (ZF.modelsKP Z) T F R L m ω i z := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  obtain_dep ⟨p, hp, ip⟩ := r.1.1.2.2 i hi
  obtain_dep ⟨h, hh, c, hc, x, hx, tr, _, valid⟩ := cert.row p hp
  have pack {q a b d : M.Domain} (qw : M.mem q ω) (aw : M.mem a ω) (bw : M.mem b ω) (dw : M.mem d ω)
      (step : Ra_si_rule_d T F R L m h c q a b d) :
      ∃ z, M.mem z ω ∧ Ra_si_instr_d k T F R L m ω i z := by
    obtain_dep ⟨z, zw, code⟩ := oc_quad_exists_l I Z hw qw aw bw dw
    exact ⟨z, zw, h, hh, c, hc, x, hx, ⟨p, hp, ip, tr⟩, q, qw, a, aw, b, bw, d, dw, code, step⟩
  have child {u y : M.Domain} (hc : Pc_read_d F h u y) :
      ∃ j, M.mem j ω ∧ Ra_si_child_d T F R h j u := by
    obtain_dep ⟨l, lh, p, hp, tr⟩ := hc
    obtain_dep ⟨j, jn, jp⟩ := r.2 p hp
    exact ⟨j, ow.transitive n hn j jn, l, lh, y, (cert.at_l ⟨p, hp, tr⟩).2.2.1, p, hp, jp, tr⟩
  obtain_dep ⟨e, he, ew⟩ := hw.1.1
  rcases valid with ⟨α, hα, _, _, head, _⟩ | ⟨u, hu, y, hy, head, ch, cut⟩ |
    ⟨f, hf, u, hu, v, hv, w, hw', u', _, v', _, w', _, head, uread, vread, wread, val⟩
  · have αP := (leaf α).mpr ⟨hα, p, hp, h, hh, c, hc, x, hx, tr, head⟩
    obtain_dep ⟨a, am, aα⟩ := s.2 α αP
    exact pack ew (ow.transitive m hm a am) ew ew (.inl ⟨he, he, he, am, α, hα, aα, head⟩)
  · obtain_dep ⟨q, hq⟩ := num_exists_l k 14
    obtain_dep ⟨a, aw, ha⟩ := child ch
    exact pack (num_mem_l Z.1 hw hq) aw ew ew (.inr (.inl ⟨hq, he, he, u, hu, head, ha⟩))
  · obtain_dep ⟨q, hq⟩ := num_exists_l k (pc_tag_l f)
    obtain_dep ⟨a, aw, ha⟩ := child uread
    obtain_dep ⟨b, bw, hb⟩ := child vread
    obtain_dep ⟨d, dw, hd⟩ := child wread
    exact pack (num_mem_l Z.1 hw hq) aw bw dw (.inr (.inr ⟨f, hf, hq, u, hu, v, hv, w, hw', head, ha, hb, hd⟩))

private theorem ra_si_instr_graph_l (Z : M.Models ZF) {ω A n m B T F R L : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (cert : Ra_pc_cert_d A F T) (r : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) R n F)
    (s : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L m B)
    (leaf : Ra_pc_leaves_d T F B) :
    ∃ S, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S n ω ∧
      ∀ i z, Rd_entry_d i z S → Ra_si_instr_d (ZF.modelsKP Z) T F R L m ω i z := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  let ρ : Env M 6 := ⟨fun i => [ω, m, L, R, F, T].get i, fun _ => T⟩
  let φ : BinarySchema 6 := {
    code := closedₛ ra_si_least_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i z : φ.denote ρ i z ↔ Ra_si_least_d k T F R L m ω i z := by
    simp only [φ, schema_read, ra_si_least_sat_l k]; rfl
  have total i (hi : M.mem i n) : ∃ z, φ.denote ρ i z := by
    let ψ : UnarySchema 7 := {
      code := closedₛ ra_si_instr_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have read b : ψ.denote (ρ.push i) b ↔ Ra_si_instr_d k T F R L m ω i b := by
      simp only [ψ, schema_read]
      balance [ra_si_instr_sat_l]
    obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d Z ψ (ρ.push i) ω
    have mem b := (hB b).trans (and_congr_right fun _ => read b)
    obtain_dep ⟨z, zw, hz⟩ := ra_si_instr_exists_l Z hw hn hm cert r s leaf hi
    obtain_dep ⟨q, hq, least⟩ := ow.least_eq_l Z.1 (fun q hq => ((mem q).mp hq).1) ⟨z, (mem z).mpr ⟨zw, hz⟩⟩
    have hq' := (mem q).mp hq
    refine ⟨q, (sat i q).mpr ⟨hq'.1, hq'.2, fun b bq hb => ?_⟩⟩
    rcases least b ((mem b).mpr ⟨ow.transitive q hq'.1 b bq, hb⟩) with eq | qb
    · exact KP.mem_irrefl_d k b (eq ▸ bq)
    · exact KP.mem_irrefl_d k b ((ow.mem (ow.transitive q hq'.1 b bq)).transitive q qb b bq)
  have unique i (_ : M.mem i n) a b (ha : φ.denote ρ i a) (hb : φ.denote ρ i b) : a = b := by
    have sa := (sat i a).mp ha
    have sb := (sat i b).mp hb
    rcases ow.compare_eq_l Z.1 sa.1 sb.1 with eq | ab | ba
    · exact eq
    · exact (sb.2.2 a ab sa.2.1).elim
    · exact (sa.2.2 b ba sb.2.1).elim
  obtain_dep ⟨S, hS, sr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique (fun i z _ h => ((sat i z).mp h).1)
  exact ⟨S, hS, fun i z h => ((sat i z).mp ((sr i z).mp h).2).2.1⟩

/-- 任意内部有限的真实推导都能提取实际自然数规则列和相应的有界核验证书。 -/
theorem ra_si_trace_exists_l (Z : M.Models ZF) {ω A n m B T F R L : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (cert : Ra_pc_cert_d A F T) (r : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) R n F)
    (s : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L m B) (leaf : Ra_pc_leaves_d T F B) :
    ∃ S t X η Q, M.mem t ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S n ω ∧
      Ra_si_trace_d A n m S L T F R t X η Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨S, fn, read⟩ := ra_si_instr_graph_l Z hw hn hm cert r s leaf
  obtain_dep ⟨t, tw, bound⟩ := oc_range_nat_bound_l Z hw hn fn
  obtain_dep ⟨X, prod⟩ := ZF.exists_cartesianProduct Z I t t
  obtain_dep ⟨η, Q, sq⟩ := oc_square_exists_l Z ((hw.isOrdinal k).mem tw) prod
  have target : M.IsSetFunctionFromTo I S n t := ⟨fn.1, fn.2.1, fun i hi => by
    obtain_dep ⟨z, _, iz⟩ := fn.2.2 i hi
    exact ⟨z, bound i z iz, iz⟩⟩
  have sub b (hb : M.mem b B) := ((leaf b).mp hb).1
  refine ⟨S, t, X, η, Q, tw, fn, cert, sq, fn0_of_function_l k r.1.1,
    fn0_of_function_l k (s.1.1.mono_target_l I sub), fn0_of_function_l k target, ?_⟩
  intro i hi
  obtain_dep ⟨z, zt, iz⟩ := target.2.2 i hi
  obtain_dep ⟨h, hh, c, hc, x, hx, row, q, qw, a, aw, b, bw, d, dw, code, step⟩ := read i z iz
  obtain ⟨qt, at', bt, dt, tuple⟩ := code.square_l Z hw tw sq qw aw bw dw zt
  exact ⟨h, hh, c, hc, x, hx, z, zt, row, iz, q, qt, a, at', b, bt, d, dt, tuple, step⟩

end YesMetaZFC.SetTheory.InnerModel
