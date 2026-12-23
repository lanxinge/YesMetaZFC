import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSelection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Quotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeMinimum

/-! # 正次数商所需的低名字与选值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d g P x b A n h H D F p v w α m B : M.Domain}
variable {J L Q U G ρ σ θ K l : M.Domain}

/-- 在能读出构造序的同一个呈示中，每份可用的低理论都有低名字。 -/
def Eu_named_d (l : M.Models KP) (ω θ D σ : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) : Prop :=
  ∃ A α, M.IsOrdinal α ∧ InnerModel.Ja_value_d A α X ∧
    Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)) ∧ Rk_basis_d l ω A θ D σ hs

/-- 严格低级用一次升阶做选择，同级用可核验的低名字做选择。 -/
def Eu_access_d (l : M.Models KP) (ω θ m D σ : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (n : M.Domain) : Prop :=
  M.mem n m ∨ n = m ∧ Eu_named_d l ω θ D σ hs

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq

/-- 每份合法三元组可以分别使用不同的前一级纯公式。
从这些定义中自动取得同一个关系和一族低名字。 -/
theoremₛ Eu_quot_d.terms_l {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
    (px : M.mem p X)
    (terms : ∀ w, Rg_input_d X D σ w → Rp_term_d ω σ uq.source.model g p w) :
    Eu_named_d k ω θ D σ uq.source.model := by
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨A,α,oa,lx,old⟩ := uq.order
  exact ⟨A,α,oa,lx,old,stage.layer.terms_basis_l Z uq.source.omega oa lx uq.source.model
    uq.source.amenable ht old stage.previous prior px terms⟩

/-- 满高度时或已有一级单值生成参数时，直接获得本次商需要的合法名字。 -/
theoremₛ Eu_quot_d.named_l
    (gen : σ = θ ∨ ∃ p, M.mem p X ∧ Ra_r1_gen_d k ω c X σ p) :
    Eu_named_d k ω θ D σ uq.source.model := by
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨A,α,oa,lx,old⟩ := uq.order
  rcases gen with eq | ⟨p,px,program⟩
  · exact ⟨A,α,oa,lx,old,stage.layer.height_basis_l Z uq.source.omega oa lx uq.source.model
      uq.source.amenable ht old stage.previous eq⟩
  haveₛ⟨g,prior,terms⟩ := stage.layer.program_terms_l Z uq.source.omega oa lx uq.source.model
    uq.source.amenable ht old stage.previous px program
  exact uq.terms_l Z prior px terms

theoremₛ Eu_quot_d.access_l (access : Eu_access_d k ω θ m D σ uq.source.model n) :
    M.MemberSubset n m := by
  rcases access with lt | ⟨rfl,_⟩
  · exact (uq.source.omega.members_areOrdinals k _ uq.source.ready.2.layer.theory.unfold_l.1).transitive _ lt
  exact fun _ h => h

theoremₛ Eu_quot_d.select_l (lev : Rth_level_d k ω c X θ n A ρ)
    (access : Eu_access_d k ω θ m D σ uq.source.model n)
    {l : Nat} {Φ : (Fin (l+1) → M.Domain) → Prop} (test : Rg_def_d uq.source.model A ρ Φ) :
    ∃ Ψ, Rg_def_d uq.source.model D σ Ψ ∧ Rdf_select_d X Φ Ψ := by
  haveₛ⟨ht,stage⟩ := uq.source.ready
  have hw := uq.source.omega
  rcases access with lt | ⟨eq,_,_,oa,lx,old,basis⟩
  · haveₛ⟨_,_,oa,lx,old⟩ := uq.order
    exact test.select_above_l Z hw oa lx ht uq.source.model uq.source.amenable stage.layer stage.previous old lev lt
  subst n
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw (ht.nonempty_limit_l Z oa lx xx).1 stage.layer.theory
  exact basis.select_l Z hw oa lx uq.source.model uq.source.amenable ht old stage.layer test

end YesMetaZFC.SetTheory.LargeCardinal
