import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Model.Arithmetic.Z2.Completeness

/-! # 带数、集参数的 Σ⁰₁ 收集

先收集同时界住原见证和正规形证书的数，再由证书恢复原矩阵。
所有界均为对象数，因此推导覆盖非标准初段。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Collection
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.RCA0.Collection
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ} {φ : Matrix_m Δ}
local_alias "D" => Z2.num_l L

theorem positive_m (h : Theory.Models L ParamInd.theory_m) (hφ : Positive_m φ) : (collect_m φ).TrueIn L := by
  apply (collect_iff_m φ).mpr
  intro η K hit
  have hO := Internal.qf_m h
  obtain_dep ⟨θ, hθ, e⟩ := approximate_m.{u} hφ
  let p := ex_lt_m (.fvar .here) θ
  have eq (i q : D) : p.satisfies ((η.pushBound i).pushFree q) ↔
      ∃ y : D, Z2.lt_l y q ∧ θ.satisfies (((η.pushBound i).pushBound y).pushFree q) :=
    Internal.ex_m _ _ _
  have cert (i : D) (hi : Z2.lt_l i K) : ∃ q : D, p.satisfies ((η.pushBound i).pushFree q) := by
    obtain ⟨y, hy⟩ := hit i hi
    obtain ⟨b, hb⟩ := (e L h _).2 hy
    obtain_dep ⟨q, bq, yq⟩ := Internal.bound_m hO b y
    exact ⟨q, (eq i q).mpr ⟨y, yq, hb q bq⟩⟩
  obtain ⟨B, cover⟩ := uniform_m h p (.ex _ hθ) η K cert
  refine ⟨B, fun i hi => ?_⟩
  obtain_dep ⟨q, qB, hq⟩ := cover i hi
  obtain_dep ⟨y, yq, hy⟩ := (eq i q).mp hq
  have le := PA.le_trans_m hO (PA.le_succ_m (Fragment.robinson_m hO) q) qB
  exact ⟨y, PA.le_trans_m hO yq le, (e L h _).1 q hy⟩

/-- 正存在片段的收集由带参数归纳直接推出。 -/
theorem derives_m (hφ : Positive_m φ) : Derives ParamInd.theory_m [] (collect_m φ) :=
  FirstOrder.Completeness.strong_completeness (Automation.SyntaxNatCoding.schedule Z2.Completeness.coding_m)
    (fun _ h => positive_m h hφ)

/-- RCA₀ 的 BΣ⁰₁ 模式，允许任意长的有限数存在前缀。 -/
theorem rca_derives_m (hφ : Sigma1_m φ) : Derives Logic.Arithmetic.RCA0.theory_m [] (collect_m φ) :=
  (derives_m (sigma_positive_m hφ)).theory_weaken ParamInd.rca_extends_m

end YesMetaZFC.Model.Arithmetic.RCA0.Collection
