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
theoremₛ ja_fseq_space_l (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (wv : M.mem ω V) (dv : M.mem d V) :
    ∃ S, M.mem S V ∧ Fseq_space_d I ω d S := by
  obtain_dep ⟨a,ab,U,lu,du⟩ := (ja_limit_l K lb lv d).mp dv
  have uv := ja_value_mem_l K ab lu lv
  have cl := (ja_value_closed_l K (lb.1.mem ab) lu).1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 3) (.bound 1))
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => d),fun _ => V⟩
  have read t : φ.denote η t ↔ ∃ n, M.mem n ω ∧ Fn0_d n d t := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]
    rfl
  obtain_dep ⟨S,sv,cut⟩ := ja_separation_l Z lb.1 lv uv φ η (Fin.cases wv (fun _ => dv))
  refine ⟨S,sv,fun t => (cut t).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,h⟩
    obtain_dep ⟨n,nw,f⟩ := (read t).mp h
    exact ⟨n,nw,fn0_function_l k f⟩
  · rintro ⟨n,nw,f⟩
    exact ⟨rd_finite_seq_mem_l Z hw cl du nw (f.mono_target_l I (ja_value_trans_l K lu _ du)),
      (read t).mpr ⟨n,nw,fn0_of_function_l k f⟩⟩

end YesMetaZFC.SetTheory.InnerModel
