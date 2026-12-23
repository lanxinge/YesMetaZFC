import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompositeName

/-! # 正次数的单表查询关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R i n h D p v w B T σ : M.Domain}

/-- 高一级的纯理论关系。只存在量化一份低级理论，余下的矩阵仍由
源语言的一级存在公式给出。 -/
def Rg_def_d {interp : kpair_convention_l.Interpretation M} {n : Nat}
    (hs : Spred_d interp c X B R) (D σ : M.Domain)
    (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  ∃ Ψ : (Fin (n+1) → M.Domain) → Prop, Rs_def_d hs Ψ ∧
    ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ ∃ w, Rg_input_d X D σ w ∧ Ψ (Fin.cases w v))

variable {interp : kpair_convention_l.Interpretation M} {hs : Spred_d interp c X B R}
variable {n : Nat} {Φ : (Fin n → M.Domain) → Prop}

/-- 只要某一张低理论可用，一级公式就可忽略这张表。 -/
theoremₛ Rs_def_d.raise_l (test : Rs_def_d hs Φ) (input : Rg_input_d X D σ w) :
    Rg_def_d hs D σ Φ := by
  refine ⟨_,test.reindex_l Fin.succ,fun v _ => ?_⟩
  simp only [Fin.cases_succ]
  exact ⟨fun h => ⟨w,input,h⟩,fun ⟨_,_,h⟩ => h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Rg_input_d.mem_l (cl : Rd_closed_d X) (sub : M.MemberSubset σ X)
    (hit : Rg_input_d X D σ w) : M.mem w X := by
  obtain ⟨i,is',p,px,T,tx,_,tag⟩ := hit
  exact cl .triple i p T (sub _ is') px tx w (rd_triple_value_l Z.1 tag)

end YesMetaZFC.SetTheory.InnerModel
