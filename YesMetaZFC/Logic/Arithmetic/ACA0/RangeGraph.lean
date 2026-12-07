import YesMetaZFC.Logic.Arithmetic.ACA0.InjectionRange
import YesMetaZFC.Logic.Arithmetic.RCA0.Pairing

/-! # 从有界矩阵构造单射的内部图

对每个有见证的索引 i，只有其最小见证 x 对应的输入码能输出 (0,i)。
其余输入 t 一律输出 (1,t)。两个标记复用对象语言已有的配对关系。
-/
namespace YesMetaZFC.Logic.Arithmetic.ACA0.Range.Graph
open FirstOrder RCA0 Z2.Pairing
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
/-- 自由首槽为见证，次槽为被投影的索引。 -/
noncomputable abbrev Matrix_m (Δ : SortContext τ) := OpenFormula τ (N :: N :: Δ)
variable {Γ Δ Θ : SortContext τ}
local_alias "Num" => Term τ Γ Θ N

noncomputable def args_m (r : VariableRenaming Δ Θ) (i x : Num) : VariableSubstitution τ (N :: N :: Δ) Γ Θ :=
  fun v => match v with
  | .here => x
  | .there v => match v with
    | .here => i
    | .there v => .fvar (r v)

noncomputable def read_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (i x : Num) : Formula τ Γ Θ :=
  φ.substituteMapped (fun {s} (v : Variable ([] : SortContext τ) s) => nomatch v) (args_m r i x)

noncomputable def first_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (i x : Num) : Formula τ Γ Θ :=
  .conj (read_m φ r i x) (all_lt_m x (.neg (read_m φ r (i.weakenBound N) (.bvar .here))))

noncomputable def hit_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (t i : Num) : Formula τ Γ Θ :=
  ex_lt_m (Z2.succ_m t) (.conj (pair_m (i.weakenBound N) (.bvar .here) (t.weakenBound N))
    (first_m φ r (i.weakenBound N) (.bvar .here)))

noncomputable def output_m (φ : Matrix_m Δ) (r : VariableRenaming Δ Θ) (t y : Num) : Formula τ Γ Θ :=
  let hits := hit_m φ r (t.weakenBound N) (.bvar .here)
  let bound := Z2.succ_m t
  .disj (ex_lt_m bound (.conj hits (pair_m Z2.zero_m (.bvar .here) (y.weakenBound N))))
    (.conj (.neg (ex_lt_m bound hits)) (pair_m (Z2.succ_m Z2.zero_m) t y))

/-- z 是输入 t 与实际输出 y 的图码。乘方配对的坐标均不超过 z。 -/
noncomputable def graph_m (φ : Matrix_m Δ) : OpenFormula τ (N :: Δ) :=
  let z : OpenTerm τ (N :: Δ) N := .fvar .here
  let t : Term τ [N,N] (N :: Δ) N := .bvar (.there .here)
  let y : Term τ [N,N] (N :: Δ) N := .bvar .here
  ex_lt_m (Z2.succ_m z) (ex_lt_m (Z2.succ_m (z.weakenBound N))
    (.conj (pair_m t y (.fvar .here)) (output_m φ (fun i => .there i) t y)))

theorem first_bound_m {φ : Matrix_m Δ} (hp : Bounded_m φ) (r : VariableRenaming Δ Θ) (i x : Num) : Bounded_m (first_m φ r i x) :=
  .conj (hp.subst_m _ _) (.all _ (.neg (hp.subst_m _ _)))

theorem hit_bound_m {φ : Matrix_m Δ} (hp : Bounded_m φ) (r : VariableRenaming Δ Θ) (t i : Num) : Bounded_m (hit_m φ r t i) :=
  .ex _ (.conj (pair_bound_m _ _ _) (first_bound_m hp _ _ _))

theorem output_bound_m {φ : Matrix_m Δ} (hp : Bounded_m φ) (r : VariableRenaming Δ Θ) (t y : Num) : Bounded_m (output_m φ r t y) :=
  .disj (.ex _ (.conj (hit_bound_m hp _ _ _) (pair_bound_m _ _ _)))
    (.conj (.neg (.ex _ (hit_bound_m hp _ _ _))) (pair_bound_m _ _ _))

theorem graph_bound_m {φ : Matrix_m Δ} (hp : Bounded_m φ) : Bounded_m (graph_m φ) :=
  .ex _ (.ex _ (.conj (pair_bound_m _ _ _) (output_bound_m hp _ _ _)))

end YesMetaZFC.Logic.Arithmetic.ACA0.Range.Graph
