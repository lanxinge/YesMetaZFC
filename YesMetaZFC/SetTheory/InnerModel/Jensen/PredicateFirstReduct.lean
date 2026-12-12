import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode

/-! # 第一主码结构

在序数高度恰为第一投影的相对 Jensen 层上解释主码。记录的编号和实参列
都在这个载体内，所以原层的内部 Σ₁ 查询可以用一个谓词原子读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 投影高度的层确实是原宏层的初段，允许投影等于原层的序数高度。 -/
theorem ja_pr1_layer_l (Z : M.Models ZF) {ω A α c C ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) :
    ∃ β B, M.IsOrdinal β ∧ M.MemberSubset β α ∧ M.MemberSubset B C ∧
      M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) ρ ω β ∧ Ja_value_d A β B ∧ Ra_height_d ρ B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have ow := hw.isOrdinal k
  obtain_dep ⟨β, B, ob, mb, hB, height⟩ := ja_height_exists_l Z (A := A) hw (ja_pr1_limit_l Z hw oa hC sub hρ)
  have le : M.MemberSubset β α := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
    · exact eq ▸ fun _ h => h
    · exact oa.transitive β lt
    · obtain_dep ⟨δ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
      obtain ⟨e, _, ew⟩ := hw.1.1
      have dρ := ZF.ordinalMultiplication_isIncreasingOnOrdinals Z I ow ⟨e, ew⟩ α β oa ob lt δ ρ mul mb
      have od := ZF.ordinalMultiplication_isOrdinal Z I ow oa mul
      exact (KP.mem_irrefl_d k δ ((ja_height_l Z hw oa mul hC δ).mpr ⟨sub δ dρ, od⟩)).elim
  exact ⟨β, B, ob, le, ja_value_mono_l K le hB hC, mb, hB, height⟩

structure Ra_r1_d (k : M.Models KP) (ω A α c C ρ p β B Q d R : M.Domain) : Prop where
  index : M.IsOrdinal β ∧ M.MemberSubset β α ∧ M.IsOrdinalMultiplication (kp_pair_l k) ρ ω β
  initial : M.MemberSubset B C
  level : Ja_value_d A β B
  height : Ra_height_d ρ B
  code : Ra_mc_d k ω c C ρ p Q
  model : Spred_d (kp_pair_l k) d B Q R

/-- 向下延拓只需在投影以下截取单列主码。 -/
def Ra_column_amen_d (B Q ρ : M.Domain) : Prop :=
  ∀ ξ, M.mem ξ ρ → ∀ t, M.mem t B → ∀ U W,
    Rd_fun_d .pair t t t U → Rd_fun_d .prod ξ U ξ W → ∀ V, Ra_cut_d Q W V → M.mem V B

theorem Ra_closed_d.column_amen_l {B Q ρ : M.Domain}
    (h : Ra_closed_d Q B) (low : M.MemberSubset ρ B) : Ra_column_amen_d B Q ρ := by
  intro ξ hξ t ht U W pair prod V cut
  have uB := h.1 .pair t t t ht ht ht U pair
  balance [h.2, h.1, low]

private theorem ra_r1_query_mem_l (Z : M.Models ZF) {ω A β B ρ x t j s b q : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hB : Ja_value_d A β B) (height : Ra_height_d ρ B)
    (xr : M.mem x ρ) (jw : M.mem j ω) (bw : M.mem b ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ)
    (key : KPair_d M t j s) (tag : KPair_d M q x t) : M.mem q B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have sub : M.MemberSubset ρ B := fun x hx => ((height x).mp hx).1
  have xb := sub x xr
  have cl := (ja_value_closed_l K ob hB).1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have jb := ja_natural_mem_l Z hB xb ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
  have sb := rd_finite_seq_mem_l Z hw cl xb bw (hs.mono_target_l I sub)
  have tb := cl .opair j s j jb sb jb t (rd_opair_value_l Z.1 key)
  balance [cl .opair, rd_opair_value_l, Z.1]

theorem ra_r1_exists_l (Z : M.Models ZF) {ω A α c C ρ p Q : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (hQ : Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q) :
    ∃ β B d R, Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨β, B, ob, le, bc, mul, hB, height⟩ := ja_pr1_layer_l Z hw oa hC sub hρ
  have inc : M.MemberSubset Q B := by
    intro q hq
    obtain_dep ⟨x, t, j, s, tag, key, xr, ⟨b, bw, hs⟩, z, i, a, n, F, r, iw, idx, num, ha, ht⟩ := (hQ q).mp hq
    have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    balance [ra_r1_query_mem_l]
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  have eb := ((height e).mp (ja_pr1_omega_l Z hw oa hC hρ e ew)).1
  obtain_dep ⟨d, R, hs⟩ := spred_exists_l I Z ⟨e, eb⟩ inc
  exact ⟨β, B, d, R, ⟨ob, le, mul⟩, bc, hB, height, hQ, hs⟩

/-- 归约结构中的实际对角边等价于原层中的 Σ₁ 查询。即使查询为假，其记录仍在载体内。 -/
theorem Ra_r1_d.query_l (Z : M.Models ZF) {ω A α c C ρ p β B Q d R q t j s b a n F r i z x : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (xr : M.mem x ρ) (key : KPair_d M t j s) (tag : KPair_d M q x t)
    (bw : M.mem b ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ)
    (iw : M.mem i ω) (idx : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) z i j)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) :
    M.mem q B ∧ (Rd_entry_d q q R ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
  refine ⟨ra_r1_query_mem_l Z hw h.index.1 h.level h.height xr jw bw hs key tag, ?_⟩
  have row : M.mem q Q ↔ Rd_entry_d x t Q :=
    ⟨fun h => ⟨q, tag, h⟩, fun ⟨q', tag', h⟩ => kpair_unique_l M Z.1 tag' tag ▸ h⟩
  exact ((spred_read_l I k h.model q q).1.trans row).trans
    ((h.code.section_l Z hw key bw hs iw idx num ha).trans (and_iff_right xr))

theorem Ra_p1_d.reduct_l (Z : M.Models ZF) {ω A α c C ρ p : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (h : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) :
    ∃ β B Q d S, Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S ∧ ¬ M.mem Q C := by
  obtain_dep ⟨Q, hQ, no⟩ := h.master_l Z hw oa hC sub
  obtain_dep ⟨β, B, d, S, hR⟩ := ra_r1_exists_l Z hw oa hC sub h.1 hQ
  exact ⟨β, B, Q, d, S, hR, no⟩

end YesMetaZFC.SetTheory.InnerModel
