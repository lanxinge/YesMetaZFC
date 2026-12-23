import YesMetaZFC.SetTheory.Ord.TerminalOrder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupport

/-! # 最早缺表的有限参数与末界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω P a b t h D F u Q U W ρ K : M.Domain}

variable (k : M.Models KP) in
/-- 降序有限参数 P，最后接一个不小于 ω 的末界 a。
参数逐项严格小于 ρ，末界可以恰等于 ρ，对应空参数。 -/
set_predicate Rmp_valid_d / rmp_valid_m (ω ρ P a) in M using k,k.1,(kp_pair_l k) :=
  ⟪Ot_pair_d(ω,ρ,P,a) ∧ ω ⊆ a⟫

variable (k : M.Models KP) in
/-- D 是被检验的那一行，h 是低级常量包。先比较降序列及其末界，
再要求恰在这对参数处首次缺表。 -/
set_predicate Rmp_first_d / rmp_first_m (ω ρ D h P a) in M using k,k.1,(kp_pair_l k) :=
  ⟪Rmp_valid_d(ω,ρ,P,a) ∧ ¬ Rp_data_d(D,a,P,h) ∧
    ∀ Q b, Rmp_valid_d(ω,ρ,Q,b) → Ot_lt_d(Q,b,P,a) → Rp_data_d(D,b,Q,h)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 将末界一并放入降序列，在所有缺表候选中取字典序最小元。 -/
theoremₛ rmp_least_l (hw : M.IsOmega ω) (ord : M.IsOrdinal ρ)
    (hp : Rmp_valid_d k ω ρ P a) (miss : ¬ Rp_data_d D a P h) :
    ∃ Q b, Rmp_first_d k ω ρ D h Q b ∧
      ((Q = P ∧ b = a) ∨ Ot_lt_d Q b P a) ∧
      ∀ U u, Rmp_first_d k ω ρ D h U u → Q = U ∧ b = u := by
  obtainₛ W,pow := ⟪𝒫(ρ)⟫
  obtainₛ F,_rel,read := ⟪Q,b ∈ W | Rmp_valid_d(ω,ρ,Q,b) ∧ ¬ Rp_data_d(D,b,Q,h)⟫ using I
  have law Q b : Rd_entry_d Q b F ↔ Rmp_valid_d k ω ρ Q b ∧ ¬ Rp_data_d D b Q h :=
    (read _ _).trans ⟨fun t => t.2.2,fun t =>
      ⟨(pow _).mpr t.1.1.1.2.1,(pow _).mpr t.1.1.2.2.2,t⟩⟩
  have yes := (law _ _).mpr ⟨hp,miss⟩
  haveₛ⟨Q,b,qb,least⟩ := ot_least_l Z hw ord ⟨P,a,yes⟩ fun _ _ hit => ((law _ _).mp hit).1.1
  haveₛ⟨hq,no⟩ := (law _ _).mp qb
  refine ⟨Q,b,⟨hq,no,?_⟩,least _ _ yes,?_⟩
  · intro U u hu earlier
    apply Classical.byContradiction
    intro bad
    rcases least _ _ ((law _ _).mpr ⟨hu,bad⟩) with ⟨rfl,rfl⟩ | lt
    · exact earlier.asymm_l Z hw ord hu.1 hu.1 earlier
    exact earlier.asymm_l Z hw ord hu.1 hq.1 lt
  intro U u first
  exact (least _ _ ((law _ _).mpr ⟨first.1,first.2.1⟩)).resolve_right
    fun lt => no (first.2.2 Q b hq lt)

end YesMetaZFC.SetTheory.InnerModel
