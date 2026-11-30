import YesMetaZFC.Model.Forcing.Applications.Cohen.FiniteParameters
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.SetTheory.CountableGround
import YesMetaZFC.Model.SetTheory.ProjectSoundness

/-! # Cohen 扩张中选择公理的反模型
取整个 Cohen 行族 A，使用现有的 HOD(A) 模型定理。若 A 有序数枚举，则该图的
有限参数之外仍有一条行；枚举在某个序数处唯一确定这条行，与交换论证矛盾。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project

def not_choice_sentence_l : Sentence := ⟨.neg Axioms.choice.formula, Axioms.choice.freeClosed⟩

def ZF_not_AC : Theory := fun s => ZF s ∨ s = not_choice_sentence_l

end YesMetaZFC.SetTheory

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u

private theorem omega_num_l {M : Structure.{u}} (Z : M.Models ZF) {ω : M.Domain}
    (hω : M.IsOmega ω) (acc : Acc M.mem ω) : ∀ x, M.mem x ω → ∃ n, Num_d n x := by
  have num {x : M.Domain} (ax : Acc M.mem x) : M.mem x ω → ∃ n, Num_d n x := by
    induction ax with
    | intro x _ ih =>
      intro xω
      by_cases ne : ∃ y, M.mem y x
      · obtain ⟨y, yω, s⟩ := hω.exists_predecessor_of_mem_of_nonempty Z xω ne
        obtain ⟨n, ny⟩ := ih y s.predecessor_mem yω
        exact ⟨n+1, y, ny, s⟩
      · exact ⟨0, fun y yx => ne ⟨y, yx⟩⟩
  exact fun x xω => num (acc.inv xω) xω

/-- 以小图模型的可数初等子模型作为地模型，构造实际的 Project 反模型。 -/
theorem cohen_no_choice_l :
    ∃ N : Structure.{1}, N.Models ZF ∧ ¬ N.SatisfiesSentence Axioms.choice := by
  obtain ⟨M, Z, wf, enum, onto⟩ := countable_ground_l
  let ZF₀ := ZFC.models_zf_l Z
  let I := kp_pair_l (ZF.modelsKP ZF₀)
  obtain ⟨κ, hκ⟩ := ZF.exists_omega ZF₀
  obtain ⟨B, R, spec⟩ := cohen_spec_exists_l I ZF₀ κ
  have ord := (cohen_spec_top_l I ZF₀ spec).1
  obtain ⟨ω, o, l, Y, X, hω, ho, hl, hY, hX, hB, _, hR⟩ := spec
  have eq := Z.1.eq_of_same_members κ ω (fun x => ⟨hκ.2 ω hω.1 x, hω.2 κ hκ.1 x⟩)
  subst κ
  have nz {p} (hp : M.mem p B) : p ≠ B :=
    fun e => KP.mem_irrefl_d (ZF.modelsKP ZF₀) B (e ▸ hp)
  have O : Cond_order_d M B R B := ⟨ord.1, ord.2, fun p _ h => (nz ((hR p B).mp h).2.1 rfl).elim⟩
  have ol : o ≠ l := fun e => ho o (e.symm ▸ hl.predecessor_mem)
  have hoB := (hB o).mpr (ZF.fn_empty_l I ZF₀ hω ho)
  obtain ⟨U, hU, uo⟩ := internal_generic_l O enum onto hoB (nz hoB)
  let E := extension_l M ZF₀ B R B U
  let ZE := preserves_zf_l O ZF₀ hU
  obtain ⟨e, hv, he, inj, ords⟩ := check_map_ordinals_l O ZF₀ hU uo
  have hΩ := image_omega_l (hEN := ZE.1) e inj he ZF₀ (internal_foundation_l O ZF₀ hU) hω
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  -- 规范地嵌入不添入旧集合的成员，故保留 ω 的外部可达性。
  have acc (a : M.Domain) (ha : Acc M.mem a) : Acc E.mem (e a) := by
    induction ha with
    | intro a _ ih =>
      constructor
      intro b ba
      obtain ⟨b, bb, rfl⟩ := (he a b).mp ba
      exact ih b bb
  have std := omega_num_l ZE hΩ (acc ω (wf.apply ω))
  obtain ⟨A, nA, aA⟩ := cr_family_name_l (ω := ω) (l := l) ZF₀ hoB ω
  obtain ⟨C, hC⟩ := name_value_l (R := R) (z := B) (U := U) nA
  have members {x : E.Domain} : E.mem x C ↔
      ∃ i, M.mem i ω ∧ ∃ t, Cr_name_d M B o ω l i t ∧ Qval_d M B R B U t x := by
    constructor
    · intro xc
      obtain ⟨t, p, tp, _, tx⟩ := (qval_mem_l O ZF₀ hU hC).mp xc
      obtain ⟨_, i, iω, ht⟩ := (aA t p).mp tp
      exact ⟨i, iω, t, ht, tx⟩
    · rintro ⟨i, iω, t, ht, tx⟩
      exact (qval_mem_l O ZF₀ hU hC).mpr ⟨t, o, (aA t o).mpr ⟨rfl, i, iω, ht⟩, uo, tx⟩
  -- 行族和每条行都属于 HOD(C)。行的成员是旧自然数。
  have hseed : Hp_d (M := E) C C := by
    apply ha_of_members_l ZE (oa_parameter_l ZE true C)
    intro x xc
    apply ha_of_members_l ZE (op_member_l ZE xc)
    intro y yx
    obtain ⟨i, iω, t, ht, tx⟩ := members.mp xc
    obtain ⟨n, nω, rfl, _, _, _⟩ := (cr_name_val_l ZF₀ O hU hoB ht tx e hv).mp yx
    exact ha_ordinal_l ZE true C ((hΩ.isOrdinal (ZF.modelsKP ZE)).mem ((he ω (e n)).mpr ⟨n, nω, rfl⟩))
  let N := hp_model_l ZE C
  let ZN := hp_model_zf_l ZE C
  refine ⟨N, ZN, fun ac => ?_⟩
  -- 若 HOD(C) 满足选择公理，则 C 是某个内部序数的满射像。
  have choiceN : N.Models ZFC := ⟨ZN.1, fun s a => by
    cases a with
    | zf a => exact ZN.2 s a
    | choice => exact ac⟩
  let J := kp_pair_l (ZF.modelsKP ZN)
  let S : N.Domain := ⟨C, hseed⟩
  obtain ⟨α, f, oα, fn, surj⟩ := ZFC.ordinal_enum_l choiceN J S
  let j (a : N.Domain) : E.Domain := a.val
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have jf (a : N.Domain) (b : E.Domain) : E.mem b (j a) ↔ ∃ c, N.mem c a ∧ j c = b := by
    constructor
    · intro h
      let c : N.Domain := ⟨b, ha_trans_l a.property h⟩
      exact ⟨c, h, rfl⟩
    · rintro ⟨c, h, eq⟩
      rw [← eq]
      exact h
  have fnE := image_function_l (hEM := ZN.1) (hEN := ZE.1)
    (hPM := KP.exists_pair (ZF.modelsKP ZN)) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j ji jf fn
  obtain ⟨k, v, q, oq, vC, read⟩ := cr_op_read_l ZE hΩ std (ha_oa_l f.property) fnE.1
  obtain ⟨g, gh⟩ := Classical.axiomOfChoice (fun a : Fin k => members.mp (vC a))
  obtain ⟨t, th⟩ := Classical.axiomOfChoice (fun a : Fin k => (gh a).2)
  -- 先固定枚举的参数行，再挑出参数行之外的目标。
  let L := List.ofFn g
  obtain ⟨i, iω, ni, _⟩ := cs_fresh_l Z hω ((hB o).mp hoB).2 L
  obtain ⟨s, hs⟩ := cr_name_exists_l (ω := ω) (l := l) ZF₀ hoB i
  obtain ⟨x, hx⟩ := name_value_l (R := R) (z := B) (U := U) hs.1
  have xC := members.mpr ⟨i, iω, s, hs, hx⟩
  let xN : N.Domain := ⟨x, ha_trans_l hseed xC⟩
  obtain ⟨ξ, ξα, ξx⟩ := surj xN xC
  have oξ := image_ordinal_l j ji jf ZN.1 (fun _ h => KP.mem_minimal_exists_d (ZF.modelsKP ZE) h) (oα.mem ξα)
  have edge : Entry_d E (j ξ) x f.val :=
    (image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP ZN)) ZE.1 ξ xN f).mp ξx
  obtain ⟨a, _, aq⟩ := (ords q).mp oq
  obtain ⟨d, _, dξ⟩ := (ords (j ξ)).mp oξ
  obtain ⟨q', qc, _, _⟩ := zf_check_l M ZF₀ hoB a
  obtain ⟨ξ', ξc, _, _⟩ := zf_check_l M ZF₀ hoB d
  let ρ := ((⟨t, fun _ => o⟩ : Env M k).push q').push ξ'
  let η := ((⟨v, fun _ => C⟩ : Env E k).push q).push (j ξ)
  let φ := cr_read_s k
  let ψ := od_unique_s φ
  have sat : ψ.denote η C x := (od_unique_sat_l ZE.1 φ η C x).mpr
    ⟨(read _ _ edge x).mpr rfl, fun y => (read _ _ edge y).mp⟩
  have vq : Qval_d M B R B U q' q := aq ▸ hv a q' qc
  have vξ : Qval_d M B R B U ξ' (j ξ) := dξ ▸ hv d ξ' ξc
  have values : ∀ b, Qval_d M B R B U (((ρ.push A).push s).bound b) (((η.push C).push x).bound b) :=
    fin_cases hx (fin_cases hC (fin_cases vξ (fin_cases vq (fun b => (th b).2))))
  obtain ⟨p, up, hp⟩ := (forcing_closed_truth_l ZF₀ O hU ψ.code.erase ψ.code.closed _ _ values).mpr
    ((BinarySchema.denote_iff ψ η C x).mp sat)
  have params : ∀ b, (∃ a, Check_d M o a (ρ.bound b)) ∨
      ∃ i ∈ L, Cr_name_d M B o ω l i (ρ.bound b) :=
    fin_cases (Or.inl ⟨d, ξc⟩) (fin_cases (Or.inl ⟨a, qc⟩)
      (fun b => Or.inr ⟨g b, List.mem_ofFn.mpr ⟨b, rfl⟩, (th b).1⟩))
  exact ni (cr_unique_row_l Z O hω ho ol hX hY hB hR enum onto nA aA φ ρ L params iω
    hs (hU.proper p up).1 hp)

/-- 反模型满足原 Project 的 ZF 与显式否定句。 -/
theorem zf_not_ac_model_l : ∃ N : Structure.{1}, N.Models ZF_not_AC := by
  obtain ⟨N, zf, nac⟩ := cohen_no_choice_l
  have hn : N.SatisfiesSentence not_choice_sentence_l := by
    intro free
    apply (Formula.satisfies_neg_iff (⟨Fin.elim0, free⟩ : Env N 0) _).mpr
    intro sat
    apply nac
    intro other
    exact (Formula.closed_env_l Axioms.choice.formula Axioms.choice.freeClosed
      (ρ := ⟨Fin.elim0, free⟩) (η := ⟨Fin.elim0, other⟩) rfl).mp sat
  exact ⟨N, zf.1, fun s h => h.elim (zf.2 s) (fun e => e.symm ▸ hn)⟩

/-- 对象层 ZF 中选择公理不可推导。 -/
theorem zf_not_derives_choice_l : ¬ Derives ZF Axioms.choice := by
  intro h
  obtain ⟨N, zf, nac⟩ := cohen_no_choice_l
  exact nac (FirstOrderSemantics.sound_l zf h)

/-- 在原 Project 推导核中，ZF 既不证明选择公理，也不证明其否定。 -/
theorem ac_independent_l : ¬ Derives ZF Axioms.choice ∧ ¬ Derives ZF not_choice_sentence_l := by
  refine ⟨zf_not_derives_choice_l, fun h => ?_⟩
  let M := Model.SmallGraph.sg_structure.{0}
  have zfc : M.Models ZFC := Model.SmallGraph.sg_project_zfc
  have ac : M.SatisfiesSentence Axioms.choice := zfc.2 _ .choice
  have nac := FirstOrderSemantics.sound_l (ZFC.models_zf_l zfc) h
  obtain ⟨a⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
  exact (Formula.satisfies_neg_iff ρ Axioms.choice.formula).mp (nac ρ.free) (ac ρ.free)

end YesMetaZFC.Model.Forcing.Internal
