import YesMetaZFC.Model.Forcing.Proper.Elementary.Restriction
import YesMetaZFC.Model.Forcing.Iteration.Condition.Support
import YesMetaZFC.Model.Forcing.Proper.Elementary.Cofinal
import YesMetaZFC.Model.Forcing.Proper.Master.Basic

section _merged_0_Support
/-! # 内部初等模型中的条件支撑

支撑是实际图的定义域。其全部坐标落在原图的传递闭包中，故支撑仍属于 H(χ)；
内部初等性将唯一的定义域取回 N，再由可数集合闭包得到支撑包含于 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

theorem smem_coord_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {c H T}
    (hM : Smdl_d I c H T) (hT : ∀ x y, M.PairMember I x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hH : M.TransitiveSet H) (p D : (smdl_structure_l I (R := T) hM.2.1).Domain) :
    Coord_d (smdl_structure_l I (R := T) hM.2.1) p D ↔ Coord_d M p.val D.val := by
  let L := smdl_structure_l I (R := T) hM.2.1
  constructor
  · intro h i
    constructor
    · intro hi
      let i' : L.Domain := ⟨i, hH D.val D.property i hi⟩
      obtain_dep ⟨s, hs⟩ := (h i').mp ((smem_member_l I hM hT i' D).mpr hi)
      exact ⟨s.val, (smem_entry_l I hM hT hH i' s p).mp hs⟩
    · rintro ⟨s, hs⟩
      have ht := trans_entry_l hH p.property hs
      let i' : L.Domain := ⟨i, ht.1⟩
      exact (smem_member_l I hM hT i' D).mp ((h i').mpr
        ⟨⟨s, ht.2⟩, (smem_entry_l I hM hT hH i' _ p).mpr hs⟩)
  · intro h i
    rw [smem_member_l I hM hT i D, h i.val]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨⟨s, (trans_entry_l hH p.property hs).2⟩, (smem_entry_l I hM hT hH i _ p).mpr hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.val, (smem_entry_l I hM hT hH i s p).mp hs⟩

/-- 实际坐标集属于 N；不要求原图单值、支撑可数或 χ 正则。 -/
theorem selem_coord_l (hZF : M.Models ZF) {ω χ H c T d N S p D}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ)
    (hH : H_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) χ H)
    (hT : ∀ x y, M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) x y T ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) c d H T N S)
    (hElem : Selem_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω c d)
    (hp : M.mem p N) (hD : Coord_d M p D) : M.mem D N := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let L := smdl_structure_l I (R := T) hSub.source.2.1
  let Q := smdl_structure_l I (R := S) hSub.target.2.1
  let ρ : Env L 1 := ⟨fun _ => ⟨p, hSub.subset p hp⟩, fun _ => ⟨p, hSub.subset p hp⟩⟩
  let η : Env Q 1 := ⟨fun _ => ⟨p, hp⟩, fun _ => ⟨p, hp⟩⟩
  let φ : UnarySchema 1 := { code := closedₛ coord_m (.bound 1) .newest }
  have htr := ZF.h_transitive_l I hZF hH
  have hφ (a : L.Domain) : φ.denote ρ a ↔ Coord_d M p a.val := by
    apply (UnarySchema.read_open _ _ ρ a).trans
    exact (coord_sat_l L (smem_ext_l I hSub.source hT htr hZF.1) _ _ _).trans
      (smem_coord_l I hSub.source hT htr _ a)
  obtain_dep ⟨U, μ, hU, hμ, hu⟩ := (hH p).mp (hSub.subset p hp)
  have hDH := (hH D).mpr (ZF.hmem_of_subset_l I hZF hχ hU.1 (fun i hi => by
    obtain_dep ⟨s, hs⟩ := (hD i).mp hi
    exact (trans_entry_l hU.1 hU.2.1 hs).1) hμ hu)
  obtain_dep ⟨a, ha⟩ := selem_witness_l I hZF hω hSub hElem φ ρ η (fun _ => rfl)
    ⟨⟨D, hDH⟩, (hφ _).mpr hD⟩
  exact coord_unique_l M hZF.1 ((hφ _).mp ha) hD ▸ a.property

/-- N 中可数支撑条件的每个非平凡坐标都属于 N，包括内部非标准指标。 -/
theorem row_supp_subset_model_l (hZFC : M.Models ZFC) {ω χ H c T d N S p}
    (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hT : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y T ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c d H T N S)
    (hElem : Selem_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω c d)
    (hωN : M.mem ω N) (hp : M.mem p N)
    (hs : Row_supp_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) true ω p) :
    ∀ i s, Entry_d M i s p → M.mem i N := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨D, hD, hd⟩ := hs
  have hDN := selem_coord_l hZF hω hχ.isLimitOrdinal hH hT hSub hElem hp hD
  have hDN' := selem_countable_subset_l I hT hZFC hω hχ hωχ hH hSub hElem hωN hDN hd
  exact fun i s his => hDN' i ((hD i).mpr ⟨s, his⟩)

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Support

section _merged_1_Sequence
/-! # 极限 proper 构造的实际内部指标与稠密集序列

同一个内部 ω 同时编号共尾阶段及 N 的全部稠密集。阶段取自 N∩β，且 N 中
可数支撑条件的全部非平凡坐标已落在 γ=sup(N∩β) 以下。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

/-- 内部可数 N 的全部稠密集可在原 ZF 中枚举；载体本身作为默认稠密集。 -/
theorem mstr_dense_sequence_l (hZF : M.Models ZF) {ω N D V}
    (hN : M.CardinalLessOrEqual (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) N ω)
    (hD : M.mem D N) (L : Cond_order_d M D V D) :
    ∃ E, M.IsSetFunctionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) E ω N ∧
      (∀ i X, Entry_d M i X E → Dense_set_d M D V D X) ∧
      ∀ X, M.mem X N → Dense_set_d M D V D X → ∃ i, M.mem i ω ∧ Entry_d M i X E := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 2 := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push V
  let φ : UnarySchema 2 := { code := closedₛ dense_set_m (.bound 2) (.bound 1) (.bound 2) .newest }
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ N
  have mem X : M.mem X C ↔ M.mem X N ∧ Dense_set_d M D V D X :=
    (hC X).trans (and_congr_right fun _ => readₛ dense_set_sat_l M hZF.1 _ _ _ _ _)
  have hDC : M.mem D C := (mem D).mpr ⟨hD,
    (fun p hp => ⟨hp, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hp)⟩),
    fun p hp hn => ⟨p, ⟨hp, hn, L.refl p hp⟩, hp⟩⟩
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection hZF I (fun X hX => ((mem X).mp hX).1)
  obtain_dep ⟨g, hg⟩ := hN
  obtain_dep ⟨h, hh⟩ := ZF.exists_compositionInjection hZF I hf hg
  obtain_dep ⟨E, hE, he⟩ := ZF.injection_retract_l I hZF hh (fun _ h => h) hDC
  refine ⟨E, hE.mono_target_l I (fun X hX => ((mem X).mp hX).1),
    fun _ _ hi => ((mem _).mp (hE.output_mem_of_pairMember hi)).2, fun X hXN hX => ?_⟩
  obtain_dep ⟨i, hi, hXi⟩ := hh.1.2.2 X ((mem X).mpr ⟨hXN, hX⟩)
  exact ⟨i, hi, he X i hXi⟩

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 一次构造极限证明所需的两张内部 ω 图，并证明原 N 条件的支撑界。 -/
theorem row_model_sequence_l {ω χ H c T d N S β α D V}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hT : ∀ x y, M.PairMember I x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H T N S) (hElem : Selem_d I ω c d)
    (hN : M.CardinalLessOrEqual I N ω) (hωN : M.mem ω N)
    (hβ : M.IsLimitOrdinal β) (hβN : M.mem β N) (hαβ : M.mem α β) (hαN : M.mem α N)
    (hD : M.mem D N) (L : Cond_order_d M D V D) :
    ∃ A γ F E, (∀ x, M.mem x A ↔ M.mem x N ∧ M.mem x β) ∧
      M.IsCofinalSubset A γ ∧ M.MemberSubset γ β ∧ M.IsSetFunctionFromTo I F ω A ∧
      M.IsCofinalNondecreasingOrdinalSequence I F ω γ ∧
      (∀ i x, Entry_d M i x F → M.mem α x) ∧ M.IsSetFunctionFromTo I E ω N ∧
      (∀ i X, Entry_d M i X E → Dense_set_d M D V D X) ∧
      (∀ X, M.mem X N → Dense_set_d M D V D X → ∃ i, M.mem i ω ∧ Entry_d M i X E) ∧
      ∀ p, M.mem p N → Row_d M β p → Row_supp_d I true ω p → Row_d M γ p := by
  obtain_dep ⟨A, γ, F, hA, hγ, hγβ, hF, hc, hα⟩ := selem_cofinal_sequence_l I hZF hω
    (ZF.h_transitive_l I hZF hH) hT hSub hElem hN hβ hβN hαβ hαN
  obtain_dep ⟨E, hE, hd, he⟩ := mstr_dense_sequence_l hZF hN hD L
  refine_pack ⟨A, γ, F, E, hA, hγ, hγβ, hF, hc, hα, hE, hd, he, fun p hp hr hs => ?_⟩
  exact ⟨hr.graph, hr.functional, fun i s his => hγ.2.1 i ((hA i).mpr
    ⟨row_supp_subset_model_l hZFC hω hχ hωχ hH hT hSub hElem hωN hp hs i s his, hr.domain i s his⟩)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Sequence
