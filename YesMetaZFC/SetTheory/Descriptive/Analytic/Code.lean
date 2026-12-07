import YesMetaZFC.SetTheory.Descriptive.Tree.Trace
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部解析码

解析码采用 Borel 关系码加一个 Baire 见证投影。码的合法性、集合解释和全部
见证都在模型内；可数并接收实际内部码族，不把逐项存在替换成选择函数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Aden_d / aden_m (ω A B J c K) in M using I :=
  ⟪∃ R, bden_sat_l(ω, A, A, B, c, R) ∧ pr_sat_l(B, J, R, K)⟫

theorem aden_mem_l {ω A B J c K} (h : Aden_d I ω A B J c K) (x : M.Domain) :
    M.mem x K ↔ M.mem x B ∧ ∃ y z,
      M.mem y B ∧ M.mem z B ∧ Rp_d I J x y z ∧ Bsat_d I ω A A c z := by
  obtain_dep ⟨R, hR, hK⟩ := h
  refine (hK x).trans (and_congr_right fun _ => exists_congr fun y => exists_congr fun z => ?_)
  exact and_congr_right fun _ => and_congr_right fun hz => and_congr_right fun _ =>
    (hR z).trans ⟨And.right, fun h => ⟨hz, h⟩⟩

theorem aden_exists_unique_l (hZF : M.Models ZF) (ω A B J c : M.Domain) :
    ∃ K, Aden_d I ω A B J c K ∧ ∀ L, Aden_d I ω A B J c L → L = K := by
  obtain_dep ⟨R, hR, hu⟩ := bden_exists_unique_l I hZF ω A A B c
  obtain_dep ⟨K, hK⟩ := pr_exists_l I hZF B J R
  exact ⟨K, ⟨R, hR, hK⟩, fun L ⟨Q, hQ, hL⟩ => pr_unique_l I hZF.1 (hu Q hQ ▸ hL) hK⟩

set_predicate An_d / an_m (ω A B J K) in M using I :=
  ⟪∃ c, bcode_sat_l(ω, A, A, c) ∧ Aden_d(ω, A, B, J, c, K)⟫

theorem an_proj_l {ω A B J K : M.Domain} : An_d I ω A B J K ↔
    ∃ R, Borel_d I ω A A B R ∧ Pr_d I B J R K :=
  ⟨fun ⟨c, hc, R, hR, hK⟩ => ⟨R, ⟨c, hc, hR⟩, hK⟩,
    fun ⟨R, ⟨c, hc, hR⟩, hK⟩ => ⟨c, hc, R, hR, hK⟩⟩

set_predicate Coan_d / coan_m (ω A B J K) in M using I :=
  ⟪∃ L, An_d(ω, A, B, J, L) ∧ cm_sat_l(B, L, K)⟫

/-- 可数并直接合并 Borel 关系码，再交换指标与实数见证的存在量词。 -/
theorem an_union_l (hZF : M.Models ZF) {ω A B J H} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (hH : Bfam_d I ω A A H) : ∃ K, An_d I ω A B J K ∧
      ∀ x, M.mem x K ↔ ∃ i c L, M.PairMember I i c H ∧ Aden_d I ω A B J c L ∧ M.mem x L := by
  obtain_dep ⟨c, hc, hv⟩ := bcode_union_l I hZF hω hA hH
  obtain_dep ⟨K, hK, _⟩ := aden_exists_unique_l I hZF ω A B J c
  refine ⟨K, ⟨c, hc, hK⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨hxB, y, z, hy, hz, hp, hvz⟩ := (aden_mem_l I hK x).mp hx
    obtain_dep ⟨i, d, hid, hdz⟩ := (hv z).mp hvz
    obtain_dep ⟨L, hL, _⟩ := aden_exists_unique_l I hZF ω A B J d
    exact_pack ⟨i, d, L, hid, hL, (aden_mem_l I hL x).mpr ⟨hxB, y, z, hy, hz, hp, hdz⟩⟩
  · rintro ⟨i, d, L, hid, hL, hx⟩
    obtain_dep ⟨hxB, y, z, hy, hz, hp, hdz⟩ := (aden_mem_l I hL x).mp hx
    exact (aden_mem_l I hK x).mpr ⟨hxB, y, z, hy, hz, hp, (hv z).mpr ⟨i, d, hid, hdz⟩⟩

/-- 内部闭树体的投影自动给出解析集的实际实例。 -/
theorem an_tree_l (hZF : M.Models ZF) {ω A B J} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (T : M.Domain) :
    ∃ R K, Body_d A B T R ∧ Pr_d I B J R K ∧ An_d I ω A B J K := by
  obtain_dep ⟨R, hR⟩ := tree_body_exists_l (ZF.modelsKP hZF) A B T
  obtain_dep ⟨K, hK⟩ := pr_exists_l I hZF B J R
  exact ⟨R, K, hR, hK, an_proj_l I |>.mpr ⟨R, tree_body_borel_l I hZF hω hA ha hR, hK⟩⟩

/-- 同一码族的余解析补集之交；由可数并的补得到，不选择实数见证。 -/
theorem coan_inter_l (hZF : M.Models ZF) {ω A B J H} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (hH : Bfam_d I ω A A H) : ∃ K, Coan_d I ω A B J K ∧
      ∀ x, M.mem x K ↔ M.mem x B ∧ ∀ i c L,
        M.PairMember I i c H → Aden_d I ω A B J c L → ¬ M.mem x L := by
  obtain_dep ⟨U, hu, hv⟩ := an_union_l I hZF (B := B) (J := J) hω hA hH
  obtain_dep ⟨K, hK⟩ := cm_exists_l (ZF.modelsKP hZF) B U
  refine ⟨K, ⟨U, hu, hK⟩, fun x => (hK x).trans (and_congr_right fun _ => ?_)⟩
  exact (not_congr (hv x)).trans ⟨fun h i c L hi hl hx => h ⟨i, c, L, hi, hl, hx⟩,
    fun h ⟨i, c, L, hi, hl, hx⟩ => h i c L hi hl hx⟩

end YesMetaZFC.SetTheory.Descriptive
