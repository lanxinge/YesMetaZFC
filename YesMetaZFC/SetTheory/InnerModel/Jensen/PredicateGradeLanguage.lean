import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureTheory

/-! # 理论查询使用的语言和输入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c i D p u w m E T σ τ θ l : M.Domain}

/-- 正次数允许的两种语言。one 用一级存在式。step 的 m 是作证的低级
理论行号，允许查询该行的实际表 D，序数界必须小于其投射 σ。 -/
inductive Ru_kind (M : Structure.{u}) where
  | one
  | step (θ m D σ : M.Domain)

/-- 一次合法的低级理论查询，三元组保存实参、参数和准确的整张表。 -/
set_predicate Rg_input_d / rg_input_m (X D σ w) in M using (Extensional M) :=
  ⟪∃ i ∈ σ, ∃ p ∈ X, ∃ T ∈ X, Rth_at_d(D,i,p,T) ∧ rd_triple0_sat_l(w,i,p,T)⟫


abbrev Ru_kind.uses_table (g : Ru_kind M) : Bool :=
  match g with
  | .one => false
  | .step _ _ _ _ => true

abbrev Ru_kind.low (g : Ru_kind M) (X : M.Domain) : Prop :=
  match g with
  | .one => True
  | .step _ _ _ σ => M.MemberSubset σ X

/-- 理论行的真实解释。首行逐条读主码，后继行使用指定的低理论。 -/
abbrev Ru_row_d (l : M.Models KP) (ω c X θ D : M.Domain) (g : Ru_kind M) : Prop :=
  match g with
  | .one => Rth_base_d l ω c X θ D
  | .step _ _ E τ => Rth_next_d l ω c X θ E τ D

end YesMetaZFC.SetTheory.InnerModel
