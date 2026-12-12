import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Replacement

/-! # 坍塌模型中的完整原生 Σ₁ 替换模式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

private theorem mh_replace_sat_l (ext : Extensional M) {n} (ρ : Env M n) (φ : BinarySchema n) :
    Formula.satisfies ρ (Axioms.Schema.replacementCore φ) ↔
      (∀ x y z, φ.denote ρ x y → φ.denote ρ x z → y = z) →
      ∀ a, ∃ B, ∀ y, M.mem y B ↔ ∃ x, M.mem x a ∧ φ.denote ρ x y := by
  have p₁ x y z : (((ρ.push x).push y).push z).reindex Axioms.Schema.ReplacementEmbedding.firstOutput =
      (ρ.push x).push y := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  have p₂ x y z : (((ρ.push x).push y).push z).reindex Axioms.Schema.ReplacementEmbedding.secondOutput =
      (ρ.push x).push z := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  have p₃ a B y x : ((((ρ.push a).push B).push y).push x).reindex Axioms.Schema.ReplacementEmbedding.imageBody =
      (ρ.push x).push y := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  simp only [BinarySchema.denote_iff, Axioms.Schema.replacementCore,Formula.satisfies_imp_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq ext,Formula.satisfies_exists_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,Formula.satisfies_rename,
    p₁,p₂,p₃]
  exact imp_congr ⟨fun h x y z hy hz => h x y z ⟨hy,hz⟩,fun h x y z p => h x y z p.1 p.2⟩ Iff.rfl

/-- 原替换公理的所有 Σ₁ 实例，包含未处处定义的单值关系。 -/
noncomputable def Mh_sigma1_replacement_d (N : Structure) : Prop :=
  ∀ {n} (φ : BinarySchema n), Formula.IsSigma1 φ.code.erase → N.SatisfiesSentence (Axioms.Schema.replacement φ)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 先分离出定义域，再收集输出并在收集界内取精确像集。 -/
theorem mh_h_sigma1_replacement_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (src : Smem_d I c K R) :
    Mh_sigma1_replacement_d (smdl_structure_l I (R := R) src.1.2.1) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have ext := smem_ext_l I src.1 src.2 (ZF.h_transitive_l I Z hK) Z.1
  intro n φ sigma
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.replacementCore φ)).mpr
  intro b
  let ρ : Env L n := ⟨b,f⟩
  apply (mh_replace_sat_l ext ρ φ).mpr
  intro unique a
  let dom : UnarySchema n := {code := .existsE φ.code}
  have read x : dom.denote ρ x ↔ ∃ y, φ.denote ρ x y := Iff.rfl
  obtain_dep ⟨D,dd⟩ := mh_h_separation_l CM lim hK src dom ρ a
  obtain_dep ⟨B,bb⟩ := mh_h_sigma1_collection_l CM hw lim wθ hK src φ sigma ρ D
    (fun x h => (read x).mp ((dd x).mp h).2)
  obtain_dep ⟨E,ee⟩ := mh_h_separation_l CM lim hK src φ.imageMembership (ρ.push a) B
  refine ⟨E,fun y => (ee y).trans ?_⟩
  have sat := Formula.satisfies_imageMembership_iff ρ φ a y
  refine ⟨fun h => sat.mp h.2,fun h => ⟨?_,sat.mpr h⟩⟩
  obtain_dep ⟨x,xa,xy⟩ := h
  obtain_dep ⟨v,vB,xv⟩ := bb x ((dd x).mpr ⟨xa,(read x).mpr ⟨y,xy⟩⟩)
  exact unique x v y xv xy ▸ vB

/-- 同一原生替换实例逐句送过坍塌。 -/
theorem mh_collapse_sigma1_replacement_l {ω θ K c R N d S j : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S)
    (map : Smap_d I ω d c N K j) : Mh_sigma1_replacement_d (smdl_structure_l I (R := S) src.1.2.1) :=
  fun φ sigma => mh_collapse_sentence_l CM hw dst src map _ (mh_h_sigma1_replacement_l CM hw lim wθ hK dst φ sigma)

end YesMetaZFC.SetTheory.Pmax
