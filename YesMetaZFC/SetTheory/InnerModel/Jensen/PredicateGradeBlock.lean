import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSecondBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeGraph

/-! # 任意纯理论行的存在块
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x a A n z t D p u v α η B T N σ θ : M.Domain}
variable {K : M.Domain}

section
variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (D σ : M.Domain) {l : Nat} (φ : Formula 1 (l+3))

/-- 一个成功见证。头三个槽存理论的界、参数和整张表。 -/
def Rg_case_d (v : Fin (l+3) → M.Domain) : Prop :=
  Rs_sat_d hs φ v ∧ M.mem (v 0) σ ∧ Rth_at_d D (v 0) (v 1) (v 2)

/-- 量化完整见证，矩阵仍为一级公式。 -/
def Rg_block_d (v : Fin l → M.Domain) : Prop :=
  ∃ t, M.mem t X ∧ ∃ x, M.mem x X ∧ ∃ i, M.mem i X ∧
    Rg_case_d hs D σ φ (Fin.cases i (Fin.cases x (Fin.cases t v)))
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rth_level_d.case_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (lev : Rth_level_d k ω c X θ n D σ) {l : Nat} {φ : Formula 1 (l+3)}
    (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed) : Rg_def_d hs D σ (Rg_case_d hs D σ φ) := by
  haveₛ⟨tag,_⟩ := lev.table_test_l Z hs tr
  let arg : Fin 3 → Fin (l+3) := fun i => [2,0,1].get i
  exact (rs_sat_def_l hs s1 cl).guard_l (tag.reindex_l arg)

/-- 下一行每张完整表的所有条目，都由同一个存在块判定。
这里允许理论行号为模型中的任意自然数。 -/
theoremₛ rg_block_formula_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {A B α c X R D σ a p T}, M.IsOrdinal α → Ja_value_d A α X →
      ∀ hs : Spred_d I c X B R, Ra_closed_d B X → M.MemberSubset σ X →
      M.mem a X → M.mem p X → Rth_positive_d k ω c X D σ a p T →
      ∀ z, M.mem z X → (M.mem z T ↔ Rg_block_d hs D σ φ (fun i => [z,a,p].get i)) := by
  haveₛ⟨φ,s1,cl,read⟩ := rth_matrix_l Z hw
  refine ⟨φ,s1,cl,?_⟩
  intro A B α c X R D σ a p T oa lx hs cx sx ax px tab z zx
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 3 := envₛ[⟨z,zx⟩,⟨a,ax⟩,⟨p,px⟩]
  have test (i x t : N.Domain) := by
    have law := (rs_sat_iff_l hs cl (((η.push t).push x).push i)).trans (read oa lx hs cx _)
    have eq : (fun j => ((((η.push t).push x).push i).bound j).val) =
        Fin.cases i.val (Fin.cases x.val (Fin.cases t.val (fun j : Fin 3 => [z,a,p].get j))) := by rowₛ
    rw [eq] at law
    exact law
  rw [tab z]
  constructor
  · rintro ⟨i,is',x,xx,t,tx,hit,u,key,row⟩
    have ix := sx _ is'
    have ux := key.closed_l k cx.1 px ix xx tx
    exact ⟨t,tx,x,xx,i,ix,(test ⟨i,ix⟩ ⟨x,xx⟩ ⟨t,tx⟩).mpr ⟨u,ux,se_quad_l.mpr key,row⟩,is',hit⟩
  rintro ⟨t,tx,x,xx,i,ix,yes,is',hit⟩
  haveₛ⟨u,_,key,row⟩ := (test ⟨i,ix⟩ ⟨x,xx⟩ ⟨t,tx⟩).mp yes
  exact ⟨i,is',x,xx,t,tx,hit,u,se_quad_l.mp key,row⟩

end YesMetaZFC.SetTheory.InnerModel
