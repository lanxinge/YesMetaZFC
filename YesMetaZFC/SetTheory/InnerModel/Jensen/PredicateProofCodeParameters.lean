import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeCover
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder

/-! # 构造推导的有限序数参数

从实际有限行表取出每个叶的序数标签。标签集属于原 Jensen 层，并可在
全部局部推导的标签族中取降序字典序最小者。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_pc_leaf_row_d / ra_pc_leaf_row_m (T p b) in M :=
  ⟪∃ n ∈ T, ∃ c ∈ T, ∃ x ∈ T, rd_triple0_sat_l(p, n, c, x) ∧ Pc_leaf_d(T, c, b)⟫

private theorem ra_pc_leaf_row_delta_l {n} (T p b : Term n) : (ra_pc_leaf_row_m T p b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (pc_leaf_delta_l ..))))

set_predicate Ra_pc_leaves_d / ra_pc_leaves_m (T F P) in M :=
  ⟪∀ b, b ∈ P ↔ b ∈ T ∧ ∃ p ∈ F, Ra_pc_leaf_row_d(T, p, b)⟫

private theorem ra_pc_leaves_exists_l (k : M.Models KP) (T F : M.Domain) : ∃ P, Ra_pc_leaves_d T F P := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (ra_pc_leaf_row_m (.bound 3) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (ra_pc_leaf_row_delta_l ..) }
  let ρ : Env M 2 := ⟨fun i => [F, T].get i, fun _ => T⟩
  obtain_dep ⟨P, hP⟩ := KP.separation_exists_d k φ ρ T
  refine ⟨P, fun b => (hP b).trans (and_congr_right fun _ => ?_)⟩
  simp only [φ, schema_read, Formula.satisfies_existsMem_iff, ra_pc_leaf_row_sat_l k.1]; rfl

/-- 有效叶行的标签是真正的 Jensen 层指标。 -/
theorem Ra_pc_leaf_row_d.value_l (Z : M.Models ZF) {A T F p b : M.Domain}
    (h : Ra_pc_leaf_row_d T p b) (hf : Ra_pc_cert_d A F T) (hp : M.mem p F) :
    ∃ x, M.mem x T ∧ M.IsOrdinal b ∧ Ja_value_d A b x := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨n, _, c, _, x, hx, tag, l⟩ := h
  have r := (hf.at_l ⟨p, hp, tag⟩).2.2.2.2
  rcases r with ⟨a, _, H, _, l', hH⟩ | ⟨a, _, _, _, ⟨t, _, ht, tag'⟩, _, _⟩ | ⟨f, _, h⟩
  · have e := pc_leaf_inj_l l l'
    subst a
    exact ⟨x, hx, hH.1, (ra_history_sound_l Z hH).1⟩
  · obtain_dep ⟨s, _, hs, tag⟩ := l
    have e := (kpair_injective_l M tag tag').1
    subst t
    exact ((by decide : ¬ (0 : Nat) = 14) (num_injective_l k hs ht)).elim
  · obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, l', _⟩ := h
    exact (pc_leaf_node_false_l k l l').elim

private theorem ra_pc_leaves_finite_l (Z : M.Models ZF) {ω T F P : M.Domain} (hw : M.IsOmega ω)
    (hf : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω F) (h : Ra_pc_leaves_d T F P) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (ra_pc_leaf_row_m (.bound 2) (.bound 1) .newest) }
  have sat p b : φ.denote ρ p b ↔ M.mem b T ∧ Ra_pc_leaf_row_d T p b := by
    simp only [φ, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, ra_pc_leaf_row_sat_l Z.1]; rfl
  let ψ : UnarySchema 1 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (ra_pc_leaf_row_m (.bound 2) (.bound 1) .newest)) }
  have read p : ψ.denote ρ p ↔ ∃ b, M.mem b T ∧ Ra_pc_leaf_row_d T p b := by
    simp only [ψ, schema_read, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, ra_pc_leaf_row_sat_l Z.1]; rfl
  obtain_dep ⟨G, hG⟩ := ZF.separation_exists_d Z ψ ρ F
  apply ZF.finite_defined_image_l I Z hw (ZF.finite_subset_l I Z hf (fun p hp => ((hG p).mp hp).1)) φ ρ
  · intro p hp
    exact ((read p).mp ((hG p).mp hp).2).imp (fun b => (sat p b).mpr)
  · intro p _ a b pa pb
    obtain_dep ⟨n, _, c, _, x, _, t, l⟩ := ((sat p a).mp pa).2
    obtain_dep ⟨m, _, d, _, y, _, s, l'⟩ := ((sat p b).mp pb).2
    obtain ⟨_, rfl, _⟩ := pc_triple_inj_l t s
    exact pc_leaf_inj_l l l'
  · intro b
    refine (h b).trans ⟨?_, ?_⟩
    · rintro ⟨bT, p, hp, row⟩
      exact ⟨p, (hG p).mpr ⟨hp, (read p).mpr ⟨b, bT, row⟩⟩, (sat p b).mpr ⟨bT, row⟩⟩
    · rintro ⟨p, hp, row⟩
      exact ⟨((sat p b).mp row).1, p, ((hG p).mp hp).1, ((sat p b).mp row).2⟩

variable (k : M.Models KP) in
set_predicate Ra_pc_param_d / ra_pc_param_m (ω A C x P) in M using k, k.1, (kp_pair_l k) :=
  ⟪P ∈ C ∧ ∃ c, ∃ T ∈ C, ∃ F ∈ T, ∃ n ∈ T,
    ra_pc_cert_sat_l(A, F, T) ∧ Finite_d(ω, F) ∧ Pc_at_d(F, n, c, x) ∧ Ra_pc_leaves_d(T, F, P)⟫

theorem Ra_pc_param_d.bounds_l (Z : M.Models ZF) {ω A C x P : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet C) (h : Ra_pc_param_d (ZF.modelsKP Z) ω A C x P) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ ∀ b, M.mem b P → M.mem b C ∧ M.IsOrdinal b := by
  obtain_dep ⟨_, _, T, hT, F, _, n, _, cert, hf, _, leaves⟩ := h
  refine ⟨ra_pc_leaves_finite_l Z hw hf leaves, fun b hb => ?_⟩
  obtain_dep ⟨bT, p, hp, row⟩ := (leaves b).mp hb
  obtain_dep ⟨_, _, ob, _⟩ := row.value_l Z cert hp
  exact ⟨tr T hT b bT, ob⟩

/-- 局部构造推导的叶参数在原层内成集。 -/
theorem ra_pc_param_exists_l (Z : M.Models ZF) {ω A a C x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (hx : M.mem x C) :
    ∃ P, Ra_pc_param_d (ZF.modelsKP Z) ω A C x P := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨c, T, hT, F, fT, n, nT, cert, ff, hx⟩ := ra_pc_cover_l Z hw oa hC x hx
  obtain_dep ⟨P, hp⟩ := ra_pc_leaves_exists_l k T F
  have tr := ja_value_trans_l K hC
  have pC := rd_finite_mem_l Z hw (ja_value_closed_l K oa hC).1 hT (ra_pc_leaves_finite_l Z hw ff hp)
    (fun b hb => tr T hT b ((hp b).mp hb).1)
  exact ⟨P, pC, c, T, hT, F, fT, n, nT, cert, ff, hx, hp⟩

/-- 在原层的全部实际叶参数集之间取最小值。 -/
theorem ra_pc_param_least_l (Z : M.Models ZF) {ω A a C x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (hx : M.mem x C) :
    let k := ZF.modelsKP Z
    ∃ P, Ra_pc_param_d k ω A C x P ∧ ∀ Q, Ra_pc_param_d k ω A C x Q → P = Q ∨ Op_lt_d P Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  let ρ : Env M 4 := ⟨fun i => [x, C, A, ω].get i, fun _ => C⟩
  let φ : UnarySchema 4 := { code := closedₛ ra_pc_param_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat P : φ.denote ρ P ↔ Ra_pc_param_d k ω A C x P := by
    simp only [φ, schema_read, ra_pc_param_sat_l k]; rfl
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d Z φ ρ C
  have read P : M.mem P B ↔ Ra_pc_param_d k ω A C x P :=
    ((hB P).trans (and_congr_right fun _ => sat P)).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain_dep ⟨R, hR⟩ := ra_pc_param_exists_l Z hw oa hC hx
  obtain_dep ⟨P, hp, least⟩ := op_least_l Z I hw od ⟨R, (read R).mpr hR⟩ (fun Q hq => by
    obtain_dep ⟨fin, sub⟩ := ((read Q).mp hq).bounds_l Z hw tr
    exact ⟨fin, fun b hb => (memδ b).mpr (sub b hb)⟩)
  exact ⟨P, (read P).mp hp, fun Q hq => least Q ((read Q).mpr hq)⟩

/-- 最小叶参数集的实际降序函数图也属于原层。 -/
theorem ra_pc_param_decreasing_l (Z : M.Models ZF) {ω A a C x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (hx : M.mem x C) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ P n s, Ra_pc_param_d k ω A C x P ∧ M.mem n ω ∧ M.mem s C ∧ M.IsSetBijectionFromTo I s n P ∧
      (∀ i j u v, M.PairMember I i u s → M.PairMember I j v s → (M.mem i j ↔ M.mem v u)) ∧
      ∀ Q, Ra_pc_param_d k ω A C x Q → P = Q ∨ Op_lt_d P Q := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨P, hp, least⟩ := ra_pc_param_least_l Z hw oa hC hx
  obtain_dep ⟨fin, bound⟩ := hp.bounds_l Z hw tr
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  obtain_dep ⟨n, s, hn, hs, desc⟩ := op_decreasing_l Z I hw od fin (fun b hb => (memδ b).mpr (bound b hb))
  exact ⟨P, n, s, hp, hn, rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 hx hn
    (hs.1.1.mono_target_l I fun b hb => (bound b hb).1), hs, desc, least⟩

end YesMetaZFC.SetTheory.InnerModel
