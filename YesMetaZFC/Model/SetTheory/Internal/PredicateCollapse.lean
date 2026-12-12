import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace

/-! # 带谓词初等子结构的传递坍塌

先对真正的隶属关系作 Mostowski 坍塌，再沿同一张坍塌图取谓词迹的像。
逆图保持整个内部扩张语言的公式码。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem spred_sub_l (h : M.Models KP) {c d U A R X S : M.Domain}
    (hm : Spred_d I c U A R) (hs : Ssub_d I c d U R X S) :
    ∃ C, Spred_d I d X C S ∧ ∀ x, M.mem x C ↔ M.mem x X ∧ M.mem x A := by
  obtain ⟨C, hC⟩ := KP.intersection_exists_d h X A
  refine ⟨C, ⟨hs.target, fun x hx => ((hC x).mp hx).1, fun x y => ?_⟩, hC⟩
  rw [hs.relation x y, hm.2.2 x y, hC x]
  constructor
  · rintro ⟨hx, hy, _, _, h⟩
    exact ⟨hx, hy, h.imp_right (fun h => ⟨h.1, hx, h.2⟩)⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, hs.subset x hx, hs.subset y hy, h.imp_right (fun h => ⟨h.1, h.2.2⟩)⟩

theorem spred_sub_sigma1_l (Z : M.Models ZF) {ω c d U A R X S : M.Domain}
    (hw : M.IsOmega ω) (hm : Spred_d I c U A R) (hs : Ssub_d I c d U R X S)
    (he : Selem_d I ω c d) : S1_sub_d X U := by
  let h := ZF.modelsKP Z
  obtain ⟨C, hc, _⟩ := spred_sub_l I h hm hs
  refine ⟨hs.subset, hs.target.2.1.elim (fun x hx => ⟨⟨x, hx⟩⟩), ?_⟩
  intro hX hU n φ ρ η eq
  let p : Definitional.ClosedFormula coreSignature 1 n := .existsE φ.code
  let q := source_core_l p.erase
  have left := (spred_core_sat_l I h hc hX q ρ).trans (source_core_sat_l p.erase ρ)
  have right := (spred_core_sat_l I h hm hU q η).trans (source_core_sat_l p.erase η)
  have el := selem_source_l I Z hw hs he (spred_core_l q)
    (spred_core_closed_l q (source_core_closed_l p.erase p.closed))
    ⟨η.bound, η.free⟩ ⟨ρ.bound, ρ.free⟩ (fun i => (eq i).symm)
  exact (Definitional.ClosedFormula.denote_iff p ρ).trans
    (left.symm.trans (el.symm.trans (right.trans (Definitional.ClosedFormula.denote_iff p η).symm)))

/-- 沿实际坍塌双射搬运谓词。逆映射与坍塌后的谓词同时构造。 -/
theorem mc_spred_inverse_l (Z : M.Models ZF) {ω c X A R B F : M.Domain} (hw : M.IsOmega ω)
    (hm : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (hf : Mc_iso_d X B F) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ D d S j, Spred_d I d B D S ∧ Smap_d I ω d c B X j ∧
      M.IsSetBijectionFromTo I j B X ∧ (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => F), fun _ => A⟩
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry_m .newest (.bound 1) (.bound 3)) }
  have sat y : φ.denote ρ y ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry_sat_l h.1]; rfl
  obtain ⟨D, hD⟩ := ZF.separation_exists_d Z φ ρ B
  have spec y : M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F :=
    (hD y).trans (and_congr_right fun _ => sat y) |>.trans
      ⟨And.right, fun ⟨x, hx, hxy⟩ => ⟨(hf.function.bound_l hxy).2, x, hx, hxy⟩⟩
  obtain ⟨x, hx⟩ := hm.1.2.1
  obtain_dep ⟨b, hb, _⟩ := hf.function.2.1 x hx
  obtain_dep ⟨d, S, hs⟩ := spred_exists_l I Z ⟨b, hb⟩ (fun y hy => ((hD y).mp hy).1)
  have bij := hf.bijection_l h
  obtain_dep ⟨j, hj, hji⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have mark x y (hxy : Rd_entry_d x y F) : M.mem x A ↔ M.mem y D := by
    refine ⟨fun hx => (spec y).mpr ⟨x, hx, hxy⟩, ?_⟩
    intro hy
    obtain_dep ⟨z, hz, hzy⟩ := (spec y).mp hy
    exact hf.injective z x y hzy hxy ▸ hz
  have rel a b x y (ha : M.PairMember I a x F) (hb : M.PairMember I b y F) :
      M.PairMember I a b R ↔ M.PairMember I x y S := by
    have ax := hf.function.bound_l ha
    have by' := hf.function.bound_l hb
    have eq : a = b ↔ x = y :=
      ⟨fun e => bij.1.1.1.2 a x y ha (e.symm ▸ hb), fun e => hf.injective a b x ha (e.symm ▸ hb)⟩
    rw [hm.2.2 a b, hs.2.2 x y]
    simp only [ax.1, ax.2, by'.1, by'.2, true_and,
      hf.member a b x y ha hb, eq, mark a x ha]
  exact ⟨D, d, S, j, hs,
    smap_of_iso_l I Z hw hs.1 hm.1 hj (fun x y a b ha hb =>
      (rel a b x y ((hji x a).mp ha) ((hji y b).mp hb)).symm), hj, fun x y => hji y x, spec⟩

/-- 在完整带谓词初等性下，源谓词只沿坍塌图在子结构中的成员搬运。 -/
theorem spred_selem_collapse_l (Z : M.Models ZF) {ω c d U A R X S : M.Domain} (hw : M.IsOmega ω)
    (hu : M.TransitiveSet U) (hm : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A R)
    (hs : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U R X S)
    (he : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ B D F j, M.TransitiveSet B ∧ Mc_iso_d X B F ∧ Spred_emb_d I ω B D U A j ∧
      M.IsSetBijectionFromTo I j B X ∧ (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨B, F, hb, hf, _⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((spred_sub_sigma1_l I Z hw hm hs he).extensional_l Z.1 hu)
  obtain ⟨C, hc, cut⟩ := spred_sub_l I (ZF.modelsKP Z) hm hs
  obtain_dep ⟨D, e, T, j, hd, hj, bij, inv, hD⟩ := mc_spred_inverse_l Z hw hc hf
  refine ⟨B, D, F, j, hb, hf, ⟨e, T, c, R, hd, hm, hj.target_sub_l I Z.1 hs he⟩, bij, inv, fun y => ?_⟩
  exact (hD y).trans (exists_congr fun x => ⟨fun ⟨hx, hxy⟩ => ⟨((cut x).mp hx).2, hxy⟩,
    fun ⟨hx, hxy⟩ => ⟨(cut x).mpr ⟨(hf.function.bound_l hxy).1, hx⟩, hxy⟩⟩)

end YesMetaZFC.SetTheory.Internal
