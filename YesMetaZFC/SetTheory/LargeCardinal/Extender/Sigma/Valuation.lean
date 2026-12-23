import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Los

/-! # 商中的有界关系与逐点见证
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y b h H F p w B J L : M.Domain}
variable {Q U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
include Z u1
variable {l : Nat} {ps v : Fin l → M.Domain}

/-- 固定一列商值，用外部的集合论记号读纯有界式。 -/
theoremₛ Eu_quot_d.read_l (val : ∀ i, Rd_entry_d (ps i) (v i) J)
    (φ : Formula 1 l) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    {Φ : (Fin l → M.Domain) → Prop} (read : ∀ ρ : Env M l, Formula.satisfies ρ φ ↔ Φ ρ.bound) :
    Φ v ↔ Eu_true_d ω d L F ps Φ := by
  haveₛ⟨_,_,_,lx,_⟩ := u1.order
  haveₛ⟨y,yy⟩ := u1.target.1.2.1
  let η : Env M₂ l := ⟨fun i => ⟨v i,(u1.collapse.function.bound_l (val i)).2⟩,fun _ => ⟨y,yy⟩⟩
  have vals : ∀ i, Rd_entry_d (ps i) (η.bound i).val J := val
  have sat (ρ : Env M₁ l) : Formula.satisfies ρ (pr_base_m φ) ↔ Φ (fun i => (ρ.bound i).val) :=
    (pr_base_sat_l I k u1.source.model (ja_value_trans_l K lx) ρ φ hd).trans (read _)
  have dst : Formula.satisfies η (pr_base_m φ) ↔ Φ v :=
    (pr_base_sat_l I k u1.target u1.collapse.transitive η φ hd).trans (read _)
  have law := u1.agree_l Z vals (.bounded (.pure hd)) (pr_base_closed_l _ hc)
  have eq := law.truth_l Z u1 vals (pr_base_closed_l _ hc)
  refine dst.symm.trans (eq.trans ⟨?_,?_⟩)
  · intro large
    refine Ew_big_d.mono_l large fun _ _ h w vw => ?_
    haveₛ⟨ρ,match',ok⟩ := h w vw
    exact funext match' ▸ (sat ρ).mp ok
  intro large
  refine Ew_big_d.mono_l large fun e fe h w vw => ?_
  haveₛ⟨ρ,env⟩ := u1.environment_l Z vals fe
  have same i := ((u1.raw.node _).mp (u1.collapse.function.bound_l (val i)).1).unique_l k fe
    (env i) (vw i)
  exact ⟨ρ,same,(sat ρ).mpr (h _ env)⟩

/-- 对在源中处处有见证的可定义关系，同时取见证名字及其坍塌值。 -/
theoremₛ Eu_quot_d.choose_l (val : ∀ i, Rd_entry_d (ps i) (v i) J)
    {Φ : (Fin (l+1) → M.Domain) → Prop} (def' : Rs_def_d u1.source.model Φ)
    (total : ∀ w, (∀ i, M.mem (w i) X) → ∃ x, M.mem x X ∧ Φ (Fin.cases x w)) :
    ∃ p y, Rd_entry_d p y J ∧ Eu_true_d ω d L F (Fin.cases p ps) Φ := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have nodes i := (u1.raw.node _).mp (u1.collapse.function.bound_l (val i)).1
  haveₛ⟨p,np,hit⟩ := u1.source.witness_l Z u1.measures nodes oa lx old def'
    (u1.measures.all_l Z u1.source.omega fun e fe w eval => total w fun i => by
      haveₛ⟨x,xx,_,unique⟩ := (nodes i).value_l k fe
      exact unique _ (eval i) ▸ xx)
  haveₛ⟨y,_,py⟩ := u1.collapse.function.2.1 _ ((u1.raw.node _).mpr np)
  exact ⟨p,y,py,hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
