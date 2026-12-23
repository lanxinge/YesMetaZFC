import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 极限宏层中全部有限列组成的集合

含有字母表的较早层已经包含每一条有限列。
从这个层分离即可同时得到所有内部有限长度，无需幂集或收集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
/-- 字母表 d 可以只包含在较早的闭集 U 中，尤其可以取 U 的全部序数。
因此即使 b 仅比 U 的层号多一步，也能在本层收集全部有限列。 -/
theoremₛ ja_fseq_bound_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : Ja_value_d A b V) (wv : M.mem ω V) (dv : M.mem d V)
    (uv : M.mem U V) (cl : Rd_closed_d U) (xu : M.mem x U) (sub : M.MemberSubset d U) :
    ∃ S, M.mem S V ∧ Fseq_space_d I ω d S := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (F y B) ⟪∃ A ∈ y, ⌜fn0_m⌝ₚ(A, B, F)⟫
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  let η := envₛ[ω, d]
  have read t : φ.denote η t ↔ ∃ n, M.mem n ω ∧ Fn0_d n d t := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]
    rfl
  haveₛ⟨S,sv,cut⟩ := ja_separation_l Z ob lv uv φ η (by rowₛ)
  refine ⟨S,sv,fun t => (cut t).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,h⟩
    haveₛ⟨n,nw,f⟩ := (read t).mp h
    balance [fn0_function_l]
  · rintro ⟨n,nw,f⟩
    exact ⟨rd_finite_seq_mem_l Z hw cl xu nw (f.mono_target_l I sub),
      (read t).mpr ⟨n,nw,fn0_of_function_l k f⟩⟩

include Z in
theoremₛ ja_fseq_space_l (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (wv : M.mem ω V) (dv : M.mem d V) :
    ∃ S, M.mem S V ∧ Fseq_space_d I ω d S := by
  haveₛ⟨a,ab,U,lu,du⟩ := (ja_limit_l K lb lv d).mp dv
  have uv := ja_value_mem_l K ab lu lv
  have cl := (ja_value_closed_l K (lb.1.mem ab) lu).1
  exact ja_fseq_bound_l Z hw lb.1 lv wv dv uv cl du (ja_value_trans_l K lu _ du)

end YesMetaZFC.SetTheory.InnerModel
