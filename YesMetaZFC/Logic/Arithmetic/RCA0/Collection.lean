import YesMetaZFC.Logic.Arithmetic.RCA0.Positive
import YesMetaZFC.Logic.Arithmetic.RCA0.ParamInduction

/-! # 带混合参数的 Σ₁ 收集模式

矩阵的两个绑定槽依次为见证 y、索引 i。界 K 与统一见证界 b 都属于对象数域。
归纳矩阵把已经处理的索引限制在 i<n 且 i<K。
-/
namespace YesMetaZFC.Logic.Arithmetic.RCA0.Collection
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
variable {Δ Θ : SortContext τ}

noncomputable abbrev Matrix_m (Δ : SortContext τ) := Formula τ [N,N] Δ

noncomputable def bind_m : VariableSubstitution τ [N,N] [N,N,N] Θ :=
  fun v => match v with
    | .here => .bvar .here
    | .there .here => .bvar (.there .here)
    | .there (.there i) => nomatch i

noncomputable def lift_m (r : VariableRenaming Δ Θ) (φ : Matrix_m Δ) : Formula τ [N,N,N] Θ :=
  φ.substituteMapped bind_m (fun v => .fvar (r v))

noncomputable def premise_m (φ : Matrix_m Δ) : OpenFormula τ (N :: Δ) :=
  all_lt_m (.fvar .here) (.existsE N (φ.weakenFree N))

noncomputable def conclusion_m (φ : Matrix_m Δ) : OpenFormula τ (N :: Δ) :=
  .existsE N (all_lt_m (.fvar .here) (ex_lt_m (.bvar (.there .here)) (lift_m (fun v => .there v) φ)))

noncomputable def collect_m (φ : Matrix_m Δ) : Sentence τ := Metatheory.Formula.forall_close (.imp (premise_m φ) (conclusion_m φ))

noncomputable def cap_m (φ : Matrix_m Δ) : OpenFormula τ (N :: N :: Δ) :=
  .existsE N (all_lt_m (.fvar .here) (.imp (Z2.lt_m (.bvar .here) (.fvar (.there .here)))
    (ex_lt_m (.bvar (.there .here)) (lift_m (fun v => .there (.there v)) φ))))

theoremₛ cap_sigma_m {φ : Matrix_m Δ} (h : Bounded_m φ) : Sigma1_m (cap_m φ) :=
  .ex (.bounded (.all _ (.imp (.lt _ _) (.ex _ (h.subst_m _ _)))))

end YesMetaZFC.Logic.Arithmetic.RCA0.Collection
