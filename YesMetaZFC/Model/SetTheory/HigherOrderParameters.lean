import YesMetaZFC.Model.SetTheory.CountableGround
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
import YesMetaZFC.SetTheory.Choice

/-! # 元层谓词与函数的内部表示

只在指定内部集合上比较外部参数与对象公式。对角反例给出一个 ZFC 模型，
其中外部谓词在内部自然数上的迹无法由集合表示。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 在内部集合 A 上，外部谓词有带有限对象参数的一阶定义。 -/
noncomputable def Pred_def_on_d (A : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ n, ∃ φ : UnarySchema n, ∃ ρ : Env M n,
    ∀ x, M.mem x A → (φ.denote ρ x ↔ P x)

/-- 有界可定义性恰等价于可由对象集合表示的迹。 -/
theorem pred_def_on_iff_trace_l (sep : Sep_schema_d M) {A : M.Domain} {P : M.Domain → Prop} :
    Pred_def_on_d A P ↔ ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ P x := by
  constructor
  · rintro ⟨n, φ, ρ, h⟩
    obtain ⟨B, hB⟩ := sep φ ρ A
    exact ⟨B, fun x => (hB x).trans (and_congr_right (h x))⟩
  · rintro ⟨B, h⟩
    let φ : UnarySchema 1 := { code := .mem 0 1 }
    let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
    refine ⟨1, φ, ρ, fun x hx => ?_⟩
    exact (h x).trans ⟨And.right, fun hp => ⟨hx, hp⟩⟩

/-- 在内部定义域 A 上，外部函数的逐点等式有一阶定义。 -/
noncomputable def Fn_def_on_d (A : M.Domain) (f : {x // M.mem x A} → M.Domain) : Prop :=
  ∃ n, ∃ φ : BinarySchema n, ∃ ρ : Env M n,
    ∀ x (hx : M.mem x A) y, (φ.denote ρ x y ↔ y = f ⟨x, hx⟩)

/-- 用内部收集获得值域界，再把逐点唯一的定义兑现成内部函数图。 -/
theorem fn_def_on_iff_graph_l (Z : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {A : M.Domain} {f : {x // M.mem x A} → M.Domain} :
    Fn_def_on_d A f ↔ ∃ B F, M.IsSetFunctionFromTo I F A B ∧
      ∀ x y, M.PairMember I x y F ↔ ∃ hx : M.mem x A, y = f ⟨x, hx⟩ := by
  constructor
  · rintro ⟨n, φ, ρ, h⟩
    have total x (hx : M.mem x A) : ∃ y, φ.denote ρ x y := ⟨f ⟨x, hx⟩, (h x hx (f ⟨x, hx⟩)).mpr rfl⟩
    obtain ⟨B, hB⟩ := ZF.collection_exists_d Z φ ρ A total
    have image x (hx : M.mem x A) : M.mem (f ⟨x, hx⟩) B := by
      obtain_dep ⟨y, hy, hy'⟩ := hB x hx
      exact ((h x hx y).mp hy') ▸ hy
    obtain_dep ⟨F, hF, read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total
      (fun x hx y z hy hz => ((h x hx y).mp hy).trans ((h x hx z).mp hz).symm)
      (fun x y hx hy => ((h x hx y).mp hy).symm ▸ image x hx)
    exact ⟨B, F, hF, fun x y => (read x y).trans
      ⟨fun ⟨hx, hy⟩ => ⟨hx, (h x hx y).mp hy⟩, fun ⟨hx, hy⟩ => ⟨hx, (h x hx y).mpr hy⟩⟩⟩
  · rintro ⟨B, F, _, read⟩
    let φ : BinarySchema 1 := {
      code := closedₛ Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2) }
    let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
    refine ⟨1, φ, ρ, fun x hx y => ?_⟩
    have pred : φ.denote ρ x y ↔ M.PairMember I x y F :=
      readₛ Formula.satisfies_orderedPairMem_iff I ((ρ.push x).push y) _ _ _
    exact pred.trans ((read x y).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩)

open Internal

/-- 任意有宿主枚举的 KP 模型，其内部 ω 上存在无内部集合表示的外部谓词。 -/
theorem enumerated_no_pred_trace_l (K : M.Models KP) {ω : M.Domain} (hω : M.IsOmega ω)
    (e : Nat → M.Domain) (onto : Function.Surjective e) :
    ∃ P : M.Domain → Prop, ¬ ∃ B, ∀ x, M.mem x B ↔ M.mem x ω ∧ P x := by
  let P (x : M.Domain) := ∃ n, Num_d n x ∧ ¬ M.mem x (e n)
  refine ⟨P, fun ⟨B, hB⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := onto B
  obtain ⟨x, nx⟩ := num_exists_l K n
  have xω := num_mem_l K.1 hω nx
  have diag : M.mem x (e n) ↔ ¬ M.mem x (e n) := by
    constructor
    · intro h
      obtain_dep ⟨k, kx, no⟩ := ((hB x).mp h).2
      exact num_injective_l K kx nx ▸ no
    · exact fun no => (hB x).mpr ⟨xω, n, nx, no⟩
  have no : ¬ M.mem x (e n) := fun h => diag.mp h h
  exact no (diag.mpr no)

/-- 实际的 ZFC 模型也存在既无集合迹、又无带有限参数一阶定义的外部谓词。 -/
theorem zfc_no_pred_trace_l :
    ∃ M : Structure.{1}, M.Models ZFC ∧ ∃ ω, M.IsOmega ω ∧ ∃ P : M.Domain → Prop,
      ¬ (∃ B, ∀ x, M.mem x B ↔ M.mem x ω ∧ P x) ∧ ¬ Pred_def_on_d ω P := by
  obtain_dep ⟨M, Z, _, e, onto⟩ := countable_ground_l
  have ZF₀ := ZFC.models_zf_l Z
  obtain ⟨ω, hω⟩ := ZF.exists_omega ZF₀
  obtain ⟨P, no⟩ := enumerated_no_pred_trace_l (ZF.modelsKP ZF₀) hω e onto
  exact_pack ⟨M, Z, ω, hω, P, no, fun h => no ((pred_def_on_iff_trace_l (ZF.separates_l ZF₀)).mp h)⟩

end YesMetaZFC.SetTheory
