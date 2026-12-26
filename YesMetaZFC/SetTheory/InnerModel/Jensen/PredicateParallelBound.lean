import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelTruth

/-! # 变参数理论的统一界与条目容器
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c j γ γ' f i x y a b n t D u m E E' T U : M.Domain}
variable {ρ τ θ K l : M.Domain}

variable (k : M.Models KP) in
/-- 只要 γ 以下的序数、自然数和基本运算都在 T 中，低界表的条目就不会越出 T。 -/
set_predicate Rj_box_d / rj_box_m (ω γ T) in M using k :=
  ⟪rd_closed_sat_l(T) ∧ ω ⊆ T ∧ γ ⊆ T⟫

theoremₛ rj_box_delta_l {m} (ω γ T : Term m) : (rj_box_m ω γ T).IsDelta0 :=
  .conj (rd_step_delta_l ..) (.conj (.atom ..) (.atom ..))

/-- 函数 f 在两参数都有唯一值且界低于 γ 时，交出整张真表。 -/
def Rj_tables_d (X E γ f : M.Domain) (Φ Ψ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ u t i y, Rd_entry_d u t f → M.mem i γ → M.mem i X → M.mem y X →
    (∀ a, M.mem a X → (Φ u a ↔ a = i)) → (∀ b, M.mem b X → (Ψ u b ↔ b = y)) → Rth_at_d E i y t

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rj_fibers_d.tables_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n E ρ) {g : Ru_kind M} (row : Ru_row_d k ω c X θ E g)
    (gr : M.mem γ ρ) (box : Rj_box_d ω γ T) {Φ Ψ : M.Domain → M.Domain → Prop}
    (fib : Rj_fibers_d D T X f (Rj_query_d k ω c X g Φ Ψ)) :
    Rj_tables_d X E γ f Φ Ψ := by
  intro u t i y ut ig
  have ord := lev.unfold_l.2.1.ordinal_l ot
  exact fib.table_l Z hw ot lev row box.1 box.2.1 ut (ord.transitive _ gr _ ig)
    (fun x xi => box.2.2 x ((ord.mem gr).transitive _ ig x xi))

omit Z in
/-- 可取像的低界仍低。只需在该界上取一份真实存在的表。 -/
theoremₛ Rth_lift_d.bound_l {l : M.Models KP} (lev : Rth_level_d l ω c X θ n E ρ)
    (fn : M.IsSetFunctionFromTo (kp_pair_l l) j X Y) (lift : Rth_lift_d j E ρ E' τ)
    (gr : M.mem γ ρ) (gg : Rd_entry_d γ γ' j) : M.mem γ' τ := by
  haveₛ⟨T,tx,tab⟩ := lev.unfold_l.2.1.2 _ gr _ (fn.input_mem_of_pairMember gg)
  chaseₛ [fn] at T as ⟨U,_,tu⟩
  exact (lift _ _ _ _ _ _ gg gg tu ⟨gr,tab⟩).1

end YesMetaZFC.SetTheory.InnerModel
