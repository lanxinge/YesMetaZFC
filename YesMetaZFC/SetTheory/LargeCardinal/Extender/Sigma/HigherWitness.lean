import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeBlock
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.NamedQueries

/-! # 高次商内整份见证的逐点选取
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d P i x a b r A n H D F q p v w m : M.Domain}
variable {B J L Q T U G ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq
variable {l : Nat} {ps : Fin l → M.Domain} {v : Fin l → M.Domain}

/-- 对可选值的各级单表关系，在原来的正条件上得到见证名字。 -/
theoremₛ Eu_quot_d.choose_value_l (lev : Rth_level_d k ω c X θ n A ρ)
    (access : Eu_access_d k ω θ m D σ uq.source.model n)
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J)
    {Φ : (Fin (l+1) → M.Domain) → Prop} (test : Rg_def_d uq.source.model A ρ Φ)
    (yes : Eu_true_d ω d L F ps (fun w => ∃ x, M.mem x X ∧ Φ (Fin.cases x w))) :
    ∃ p x, Rd_entry_d p x J ∧ Eu_true_d ω d L F (Fin.cases p ps) Φ := by
  haveₛ⟨Ψ,def',pick⟩ := uq.select_l Z lev access test
  have nodes i := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
  haveₛ⟨p,np,hit⟩ := uq.source.select_l Z uq.measures nodes def' pick yes
  haveₛ⟨x,_,px⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr np)
  exact ⟨p,x,px,hit⟩

/-- 依次选整表、参数和序数界。每次仍使用原关系的存在量化，
不把上一次取最小值的公式带入下一次查询。 -/
theoremₛ Eu_quot_d.triple_l (lev : Rth_level_d k ω c X θ n A ρ)
    (access : Eu_access_d k ω θ m D σ uq.source.model n)
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J)
    {φ : Formula 1 (l+3)} (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (yes : Eu_true_d ω d L F ps (Rg_block_d uq.source.model A ρ φ)) :
    ∃ p q r a x T, Rd_entry_d p a J ∧ Rd_entry_d q x J ∧ Rd_entry_d r T J ∧
      Eu_true_d ω d L F (Fin.cases p (Fin.cases q (Fin.cases r ps)))
        (Rg_case_d uq.source.model A ρ φ) := by
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have ask := lev.case_l Z uq.source.model (ja_value_trans_l K lx) s1 cl
  haveₛ⟨r,T,rt,one⟩ := uq.choose_value_l Z lev access vals ask.exists_l.exists_l yes
  have first : ∀ i, Rd_entry_d (Fin.cases r ps i) (Fin.cases T v i) J := Fin.cases rt vals
  haveₛ⟨q,x,qx,two⟩ := uq.choose_value_l Z lev access first ask.exists_l one
  have both : ∀ i, Rd_entry_d (Fin.cases q (Fin.cases r ps) i) (Fin.cases x (Fin.cases T v) i) J :=
    Fin.cases qx first
  haveₛ⟨p,a,pa,hit⟩ := uq.choose_value_l Z lev access both ask two
  exact ⟨p,q,r,a,x,T,pa,qx,rt,hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
