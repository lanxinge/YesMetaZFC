import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageStrict

/-! # 按首次成功阶段截取初段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X e j x y δ V n D T W ξ W' x' ρ C' K C : M.Domain}

variable (e : Extensional M) in
/-- 允许按站并列。属于 V 的每个条目都严格早于被排除的每个条目。 -/
set_predicate Rst_front_d / rst_front_m (W C V) in M using e :=
  ⟪V ⊆ W ∧ ∀ x ∈ V, ∀ y ∈ W, y ∉ V → rd_entry0_sat_l(x,y,C)⟫

theoremₛ rst_front_delta_l {n} (W C V : Term n) :
    (rst_front_m W C V).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.forallMem _ (.imp (.neg (.mem ..)) (rd_entry0_delta_l ..))))

variable (e : Extensional M) in
set_predicate Rst_asymm_d / rst_asymm_m (W C) in M using e :=
  ⟪∀ x ∈ W, ∀ y ∈ W, rd_entry0_sat_l(x,y,C) → ¬ rd_entry0_sat_l(y,x,C)⟫

theoremₛ rst_asymm_delta_l {n} (W C : Term n) : (rst_asymm_m W C).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))))

/-- 目标表在源表的像中占据初段，并接收每个源条目的像。
只记录源先后关系的不对称性，足以比较两个初段。 -/
def Rst_image_d (j W T : M.Domain) : Prop :=
  (∀ x x', Rd_entry_d x x' j → M.mem x W → M.mem x' T) ∧
  ∃ C C' W', Rd_entry_d C C' j ∧ Rd_entry_d W W' j ∧
    Rst_asymm_d W C ∧ Rst_front_d W' C' T

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {Φ Ψ : M.Domain → M.Domain → Prop}
include Z

theoremₛ Rst_before_d.asymm_l (ord : M.IsOrdinal ρ)
    (lt : Rst_before_d k ω X D ρ Φ Ψ x y) : ¬ Rst_before_d k ω X D ρ Φ Ψ y x := by
  rintro ⟨δ,dr,yes,no⟩
  haveₛ⟨ξ,xd,ok⟩ := lt.down_l Z ord dr yes
  exact no (ok.mono_l ((ord.mem dr).transitive _ xd))

end YesMetaZFC.SetTheory.InnerModel
