import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaParameters

/-! # 同级代表列上的见证代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f i y A z t h v w α m B T K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (support : Ru_ready_d k ω c X d g)
include support

/-- 把单值关系代入任意次数的代表列。只要求在 T 中实际出现的参数列上
有唯一指称，允许各列在 T 以外有不同的定义域。 -/
theoremₛ Ru_ready_d.witness_l (tx : M.mem T X)
    {m : Nat} {fs : Fin m → M.Domain} (graphs : ∀ i, Ru_graph_d k ω c X g (fs i))
    (single : ∀ i t, M.mem t T → ∀ y z, Rd_entry_d t y (fs i) → Rd_entry_d t z (fs i) → y = z)
    {Φ Ψ : (Fin (m+1) → M.Domain) → Prop}
    (test : Ru_def_d hs g Ψ)
    (total : ∀ t, M.mem t T → ∃ w : Fin m → M.Domain, (∀ i, M.mem (w i) X) ∧
      (∀ i, Rd_entry_d t (w i) (fs i)) ∧ ∃ y, M.mem y X ∧ Φ (Fin.cases y w) ∧
        ∀ z, M.mem z X → (Ψ (Fin.cases z w) ↔ z = y)) :
    ∃ f, Fn0_d T X f ∧ Ru_graph_d k ω c X g f ∧
      ∀ t y, Rd_entry_d t y f → ∀ w : Fin m → M.Domain,
        (∀ i, Rd_entry_d t (w i) (fs i)) → Φ (Fin.cases y w) := by
  let good := fun y t => ∀ w : Fin m → M.Domain,
    (∀ i, Rd_entry_d t (w i) (fs i)) → Φ (Fin.cases y w)
  let pick := fun y t => ∃ w : Fin m → M.Domain, (∀ i, M.mem (w i) X) ∧
    (∀ i, Rd_entry_d t (w i) (fs i)) ∧ Ψ (Fin.cases y w)
  have rules := support.rules_l Z hw oa lx hs cl
  have def' := rules.witness_l test (fun i => support.entry_l Z hw oa lx hs cl (graphs i))
  refine support.function_l Z hw oa lx hs cl tx (Φ := good) (Ψ := pick) def' ?_
  intro t tt
  haveₛ⟨w,inside,out,y,yx,hit,only⟩ := total t tt
  have same (v : Fin m → M.Domain) (val : ∀ i, Rd_entry_d t (v i) (fs i)) : v = w :=
    funext fun i => single i t tt _ _ (val i) (out i)
  refine ⟨y,yx,fun v val => (same v val).symm ▸ hit,fun z zx => ?_⟩
  exact ⟨fun ⟨v,_,val,h⟩ => (only _ zx).mp (same v val ▸ h),
    fun h => ⟨w,inside,out,(only _ zx).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
