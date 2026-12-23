import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeAgreement

/-! # 一对行编码整个截面的包含关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω c e P x a b V n h D u Q U G ζ K : M.Domain}

variable (e : Extensional M) in
/-- 在界 a 下比较两行。界越大，关系越小。 -/
set_predicate Rmf_le_d / rmf_le_m (ω a U V) in M using e :=
  ⟪∀ x ∈ U, Rth_scope_d(ω,a,x) → x ∈ V⟫

theoremₛ rmf_le_delta_l {n} (ω a U V : Term n) :
    (rmf_le_m ω a U V).IsDelta0 :=
  .forallMem _ (.imp (rth_scope_delta_l ..) (.mem ..))

variable (e : Extensional M) in
/-- 在 U 仍包含于 V 的每个界，P 也包含于 Q。 -/
set_predicate Rmf_imp_d / rmf_imp_m (ω ζ U V P Q) in M using e :=
  ⟪∀ a ∈ ζ, Rmf_le_d(ω,a,U,V) → Rmf_le_d(ω,a,P,Q)⟫

theoremₛ rmf_imp_delta_l {n} (ω ζ U V P Q : Term n) :
    (rmf_imp_m ω ζ U V P Q).IsDelta0 :=
  .forallMem _ (.imp (rmf_le_delta_l ..) (rmf_le_delta_l ..))

variable (e : Extensional M) in
set_predicate Rmf_code_d / rmf_code_m (ω ζ G a U V) in M using e :=
  ⟪∀ P ∈ G, ∀ Q ∈ G, Rmf_le_d(ω,a,P,Q) ↔ Rmf_imp_d(ω,ζ,U,V,P,Q)⟫

theoremₛ rmf_code_delta_l {n} (ω ζ G a U V : Term n) :
    (rmf_code_m ω ζ G a U V).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rmf_le_delta_l ..) (rmf_imp_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 不用把所有截面排成序列。若 a 处成立的包含式有后来失效的，
取最早失效处的一对行；否则任一对相同行都可代表 a。 -/
theoremₛ rmf_code_l (ord : M.IsOrdinal ζ) (az : M.mem a ζ) (ne : ∃ x, M.mem x G) (ω : M.Domain) :
    ∃ U, M.mem U G ∧ ∃ V, M.mem V G ∧ Rmf_code_d ω ζ G a U V := by
  obtainₛ D,cut := ⟪b ∈ ζ | ∃ U ∈ G, ∃ V ∈ G, Rmf_le_d(ω,a,U,V) ∧ ¬ Rmf_le_d(ω,b,U,V)⟫
  by_cases bad : ∃ b, M.mem b D
  · haveₛ⟨b,bd,first⟩ := KP.mem_minimal_exists_d k bad
    haveₛ⟨bz,U,ug,V,vg,yes,no⟩ := (cut _).mp bd
    refine ⟨U,ug,V,vg,fun P pg Q qg => ⟨?_,fun h => h a az yes⟩⟩
    intro atA c cz ok
    have cb : M.mem c b := by
      rcases KP.ordinal_trichotomy_l k (ord.mem cz) (ord.mem bz) with rfl | lt | gt
      · exact (no ok).elim
      · exact lt
      exact (no (fun x xu scope => ok x xu (scope.mono_l k ((ord.mem cz).transitive _ gt)))).elim
    exact Classical.byContradiction fun miss => first c ((cut _).mpr ⟨cz,P,pg,Q,qg,atA,miss⟩) cb
  haveₛ⟨U,ug⟩ := ne
  refine ⟨U,ug,U,ug,fun P pg Q qg => ⟨?_,fun h => h a az (fun _ u _ => u)⟩⟩
  intro atA c cz _
  exact Classical.byContradiction fun miss => bad ⟨c,(cut _).mpr ⟨cz,P,pg,Q,qg,atA,miss⟩⟩

end YesMetaZFC.SetTheory.InnerModel
