import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Model.Arithmetic.ACA0.Tree
import YesMetaZFC.Logic.Arithmetic.RCA0.Pairing
import YesMetaZFC.Model.Interpretation.RelationalEnvironment

/-! # 带 oracle 的计算图公式

图模板的三个自由槽依次为输出、输入和 oracle 集。配对直接代入原算术配对图
的双排序译像，递归步复用模型内 β 步行。每个构造都保持正存在片段。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.ACA0.Tree
open Automation.RelationalTranslation (applyTemplate)
open Logic.Arithmetic.Z2.Pairing (pair_m pair_body_m)
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
abbrev Graph_m := OpenFormula τ [N, N, S]
variable {Γ Δ : SortContext τ}

abbrev input_m : Num_m Γ [N, N, S] := .fvar (.there .here)
abbrev output_m : Num_m Γ [N, N, S] := .fvar .here
abbrev oracle_m : Term τ Γ [N, N, S] S := .fvar (.there (.there .here))
abbrev one_m : Num_m Γ Δ := Logic.Arithmetic.Z2.succ_m Logic.Arithmetic.Z2.zero_m

def call_m (p : Graph_m) (A : Term τ Γ Δ S) (x y : Num_m Γ Δ) : Formula τ Γ Δ :=
  applyTemplate p (.cons y (.cons x (.cons A .nil)))

theorem call_pos_m {p : Graph_m} (hp : Positive_m p) (A : Term τ Γ Δ S) (x y : Num_m Γ Δ) :
    Positive_m (call_m p A x y) := hp.subst_m _ _


def pair_g (p q : Graph_m) : Graph_m :=
  .existsE N (.existsE N (.conj (call_m p oracle_m input_m (.bvar (.there .here)))
    (.conj (call_m q oracle_m input_m (.bvar .here))
      (pair_m (.bvar (.there .here)) (.bvar .here) output_m))))

def comp_g (p q : Graph_m) : Graph_m :=
  .existsE N (.conj (call_m q oracle_m input_m (.bvar .here)) (call_m p oracle_m (.bvar .here) output_m))

def bit_g : Graph_m :=
  let read := Logic.Arithmetic.Z2.mem_m input_m oracle_m
  .disj (.conj read (.equal one_m output_m)) (.conj (.neg read) (.equal Logic.Arithmetic.Z2.zero_m output_m))


def next_m (g : Graph_m) (X : Variable Δ S) (a : Variable Δ N) : Step_m Δ := fun i v d =>
  .existsE N (.existsE N (.conj
    (pair_m ((i.weakenBound N).weakenBound N) ((v.weakenBound N).weakenBound N) (.bvar (.there .here)))
    (.conj (pair_m (.fvar a) (.bvar (.there .here)) (.bvar .here))
      (call_m g (.fvar X) (.bvar .here) ((d.weakenBound N).weakenBound N)))))

/-- 先拆输入为 (a,n)，再从 f(a) 沿 g(a,(i,v)) 走 n 步。 -/
def prec_g (p q : Graph_m) : Graph_m :=
  let X : Variable [N,N,N,S] S := .there (.there (.there .here))
  let x : Variable [N,N,N,S] N := .there (.there .here)
  let y : Variable [N,N,N,S] N := .there .here
  (Formula.existsE N (.conj (pair_m (.fvar .here) (.bvar .here) (.fvar x))
    (.existsE N (.conj (call_m p (.fvar X) (.fvar .here) (.bvar .here))
      (walk_m (next_m q X .here) (.bvar .here) (.bvar (.there .here)) (.fvar y)))))).existsFreeTop N

theorem pair_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (pair_g p q) :=
  .ex (.ex (.conj (call_pos_m hp _ _ _) (.conj (call_pos_m hq _ _ _) (.bounded (pair_bound_m _ _ _)))))

theorem comp_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (comp_g p q) :=
  .ex (.conj (call_pos_m hq _ _ _) (call_pos_m hp _ _ _))

theorem bit_pos_m : Positive_m bit_g :=
  .bounded (.disj (.conj (.mem _ _) (.eq _ _)) (.conj (.neg (.mem _ _)) (.eq _ _)))

private theorem beta_pos_m (b c i a : Num_m Γ Δ) : Positive_m (Logic.Arithmetic.Z2.Beta.graph_m b c i a) :=
  .ex (.bounded (.conj (.eq _ _) (.lt _ _)))

theorem walk_pos_m (E : Step_m Δ) (h : ∀ {A} (i a d : Num_m A Δ), Positive_m (E i a d))
    (a n d : Num_m Γ Δ) : Positive_m (walk_m E a n d) :=
  .ex (.ex (.conj (beta_pos_m _ _ _ _) (.conj (beta_pos_m _ _ _ _)
    (.all _ (.ex (.ex (.conj (beta_pos_m _ _ _ _) (.conj (beta_pos_m _ _ _ _) (h _ _ _)))))))))

theorem prec_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (prec_g p q) := by
  apply Positive_m.exists_free_m
  refine .ex (.conj (.bounded (pair_bound_m _ _ _)) (.ex (.conj (call_pos_m hp _ _ _) (walk_pos_m _ ?_ _ _ _))))
  intro Γ i a d
  exact .ex (.ex (.conj (.bounded (pair_bound_m _ _ _))
    (.conj (.bounded (pair_bound_m _ _ _)) (call_pos_m hq _ _ _))))

end YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
