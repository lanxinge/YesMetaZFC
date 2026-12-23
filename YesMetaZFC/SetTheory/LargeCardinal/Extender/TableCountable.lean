import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.WordSequence

/-! # 以可数位置串检验一张低表的共同赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c d d' f g i b A V n t H D q μ E B C Q U : M.Domain}
variable {W G : M.Domain}

/-- 整列测试、位置串和共同赋值都在指定的模型里解释。
位置串的各项可重复，因而可直接保留不同测试间的坐标等式。 -/
set_predicate Ek_list_d / ek_list_m (ω d V B) in M :=
  ⟪B ∈ V ∧ Fn0_d(ω,V,B) ∧ ∀ i A, rd_entry0_sat_l(i,A,B) → ∀ t ∈ A, Eg_tuple_d(ω,d,t)⟫

set_predicate Ek_positions_d / ek_positions_m (ω V Q) in M :=
  ⟪Q ∈ V ∧ Fn0_d(ω,V,Q) ∧ ∀ i q, rd_entry0_sat_l(i,q,Q) → Eg_tuple_d(ω,ω,q)⟫

set_predicate Ek_solution_d / ek_solution_m (ω d B Q f) in M :=
  ⟪Fn0_d(ω,d,f) ∧ ∀ i A q, rd_entry0_sat_l(i,A,B) → rd_entry0_sat_l(i,q,Q) →
    ∃ n t, Fn0_d(n,ω,q) ∧ t ∈ A ∧ Cp0_d(n,ω,d,q,f,t)⟫

set_predicate Ek_send_d / ek_send_m (B C E) in M :=
  ⟪∀ i A X, rd_entry0_sat_l(i,A,B) → rd_entry0_sat_l(i,X,C) → rd_entry0_sat_l(A,X,E)⟫

/-- 把源内给出的一列正测试一次送出。只要求能回收目标内的共同赋值。 -/
set_predicate Ek_countable_d / ek_countable_m (ω d d' V U E) in M :=
  ⟪∀ B Q, Ek_list_d(ω,d,V,B) → Ek_positions_d(ω,V,Q) →
    Ek_positions_d(ω,U,Q) ∧ ∃ C, Ek_list_d(ω,d',U,C) ∧ Ek_send_d(B,C,E) ∧
      ∀ f ∈ U, Ek_solution_d(ω,d',C,Q,f) → ∃ g ∈ V, Ek_solution_d(ω,d,B,Q,g)⟫

/-- 从最外一张表开始回收同一列位置的赋值，反向依次消去中间字母表。 -/
theoremₛ Ek_countable_d.comp_l (comp : Ek_comp_d E H G)
    (one : Ek_countable_d ω d d' V U E) (two : Ek_countable_d ω d' μ U W H) :
    Ek_countable_d ω d μ V W G := by
  intro B Q b q
  haveₛ⟨qu,C,c,first,back⟩ := one B Q b q
  haveₛ⟨qw,D,ds,second,down⟩ := two C Q c qu
  refine ⟨qw,D,ds,?_,?_⟩
  · intro i A Y ia iy
    haveₛ⟨X,_,ix⟩ := c.2.1.2.1 i (b.2.1.bound_l ia).1
    exact (comp _ _).mpr ⟨X,first _ _ _ ia ix,second _ _ _ ix iy⟩
  intro f fw sol
  haveₛ⟨g,gu,mid⟩ := down f fw sol
  exact back _ gu mid

end YesMetaZFC.SetTheory.LargeCardinal
