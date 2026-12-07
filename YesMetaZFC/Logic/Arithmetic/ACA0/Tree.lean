import YesMetaZFC.Logic.Arithmetic.ACA0.Axioms
import YesMetaZFC.Logic.Arithmetic.Z2.Beta

/-! # 二叉树、有限步行与弱 König 引理的对象句

用 1 表示根，节点 a 的两个孩子分别为 a+a 和 S(a+a)。长度为 n 的分支前缀
由 β 码记录 n+1 个节点。集参数始终保存在自由变量上下文，量化路径集在最后进行。
-/
namespace YesMetaZFC.Logic.Arithmetic.ACA0.Tree
open FirstOrder Z2
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
local_alias "S" => Z2.sort_m.set
noncomputable abbrev Num_m (Γ Δ : SortContext τ) := Term τ Γ Δ N
noncomputable abbrev Step_m (Δ : SortContext τ) :=
  ∀ {Γ : SortContext τ}, Num_m Γ Δ → Num_m Γ Δ → Num_m Γ Δ → Formula τ Γ Δ

variable {Γ Δ : SortContext τ}

private noncomputable abbrev wk₂ (x : Num_m Γ Δ) := (x.weakenBound N).weakenBound N

noncomputable def transition_m (E : Step_m Δ) (b c i : Num_m Γ Δ) : Formula τ Γ Δ :=
  .existsE N (.existsE N (.conj
    (Z2.Beta.graph_m (wk₂ b) (wk₂ c) (wk₂ i) (.bvar (.there .here)))
    (.conj (Z2.Beta.graph_m (wk₂ b) (wk₂ c) (Z2.succ_m (wk₂ i)) (.bvar .here))
      (E (wk₂ i) (.bvar (.there .here)) (.bvar .here)))))

noncomputable def steps_m (E : Step_m Δ) (b c n : Num_m Γ Δ) : Formula τ Γ Δ :=
  .forallE N (.imp (Z2.lt_m (.bvar .here) (n.weakenBound N))
    (transition_m E (b.weakenBound N) (c.weakenBound N) (.bvar .here)))

noncomputable def walk_m (E : Step_m Δ) (x n y : Num_m Γ Δ) : Formula τ Γ Δ :=
  .existsE N (.existsE N (.conj
    (Z2.Beta.graph_m (.bvar (.there .here)) (.bvar .here) Z2.zero_m (wk₂ x))
    (.conj (Z2.Beta.graph_m (.bvar (.there .here)) (.bvar .here) (wk₂ n) (wk₂ y))
      (steps_m E (.bvar (.there .here)) (.bvar .here) (wk₂ n)))))

noncomputable def root_m : Num_m Γ Δ := Z2.succ_m Z2.zero_m
noncomputable def left_m (a : Num_m Γ Δ) := Z2.add_m a a
noncomputable def right_m (a : Num_m Γ Δ) := Z2.succ_m (left_m a)

noncomputable def edge_m (T : Variable Δ S) : Step_m Δ := fun _ a d =>
  .conj (mem_m d (.fvar T)) (.disj (.equal d (left_m a)) (.equal d (right_m a)))

/-- 以 x 为根、完全留在 T 中的步行具有任意内部长度。 -/
noncomputable def infinite_m (T : Variable Δ S) (x : Num_m Γ Δ) : Formula τ Γ Δ :=
  .conj (mem_m x (.fvar T)) (.forallE N (.existsE N
    (walk_m (edge_m T) (wk₂ x) (.bvar (.there .here)) (.bvar .here))))

/-- 优先取仍有任意长延拓的左孩子。 -/
noncomputable def choose_m (T : Variable Δ S) : Step_m Δ := fun _ a d =>
  let L := infinite_m T (left_m a)
  .conj (mem_m d (.fvar T))
    (.disj (.conj L (.equal d (left_m a))) (.conj (.neg L) (.equal d (right_m a))))

/-- B 的第 i 位决定第 i 步向右还是向左。 -/
noncomputable def direction_m (B : Variable Δ S) : Step_m Δ := fun i a d =>
  .disj (.conj (.neg (mem_m i (.fvar B))) (.equal d (left_m a)))
    (.conj (mem_m i (.fvar B)) (.equal d (right_m a)))

noncomputable def bit_step_m (T B : Variable Δ S) : Step_m Δ := fun i a d =>
  .conj (mem_m d (.fvar T)) (direction_m B i a d)

noncomputable def path_m (T B : Variable Δ S) : OpenFormula τ Δ :=
  .conj (mem_m root_m (.fvar T)) (.forallE N (.existsE N
    (walk_m (bit_step_m T B) root_m (.bvar (.there .here)) (.bvar .here))))

noncomputable def wkl_m : Sentence τ :=
  (Formula.imp (infinite_m (.here : Variable [S] S) root_m)
    ((path_m (.there .here) .here).existsFreeTop S)).forallFreeTop S

end YesMetaZFC.Logic.Arithmetic.ACA0.Tree
