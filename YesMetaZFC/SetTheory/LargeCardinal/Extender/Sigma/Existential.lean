import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Agreement

/-! # 正次数商上双向的存在量词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y b A h H F q u α B J : M.Domain}
variable {L Q U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M₂ l} {φ : Formula 1 l}
variable (val : ∀ i, Rd_entry_d (ps i) (η.bound i).val J)
include Z u1 val

/-- 正向从目标见证任取一个名字。反向先选一张一级可定义的见证图，
再在已知的矩阵上使用归纳假设。 -/
theoremₛ Eu_quot_d.exists_l {ψ : Formula 1 (l+1)} (pr : Pr_sigma1_d ψ) (cl : ψ.FreeClosed)
    (ih : ∀ q, ∀ x : M₂.Domain, Rd_entry_d q x.val J →
      Eu_agree_d Z u1 (Fin.cases q ps) (η.push x) ψ) :
    Eu_agree_d Z u1 ps η (.existsE ψ) := by
  have node i := (u1.raw.node _).mp (u1.collapse.function.bound_l (val i)).1
  by_cases yes : Formula.satisfies η (.existsE ψ)
  · haveₛ⟨x,sat⟩ := (Formula.satisfies_exists_iff ..).mp yes
    haveₛ⟨q,qg,qx⟩ := u1.collapse.onto _ x.property
    refine Ew_big_d.mono_l (ih q x qx) fun e fe h ρ env => ⟨fun _ => ?_,fun _ => yes⟩
    haveₛ⟨y,yx,qy,_⟩ := ((u1.raw.node _).mp qg).value_l k fe
    let u : M₁.Domain := ⟨y,yx⟩
    exact (Formula.satisfies_exists_iff ..).mpr ⟨u,(h (ρ.push u) (Fin.cases qy env)).mp sat⟩
  have test := rs_sat_def_l u1.source.model pr cl
  rcases u1.source.decide_l Z u1.measures node (u1.source.first_l Z test.exists_l) with pos | neg
  · haveₛ⟨A,α,oa,lx,old⟩ := u1.order
    haveₛ⟨q,nq,hit⟩ := u1.source.witness_l Z u1.measures node oa lx old test pos
    haveₛ⟨x,xy,qx⟩ := u1.collapse.function.2.1 _ ((u1.raw.node _).mpr nq)
    let u : M₂.Domain := ⟨x,xy⟩
    have vals : ∀ i, Rd_entry_d ((Fin.cases q ps : Fin (l+1) → M.Domain) i)
        ((η.push u).bound i).val J := Fin.cases qx val
    have sat := (Eu_agree_d.truth_l Z u1 vals (ih q u qx) cl).mpr hit
    exact (yes ((Formula.satisfies_exists_iff ..).mpr ⟨u,sat⟩)).elim
  refine Ew_big_d.mono_l neg fun e fe h ρ env => iff_of_false yes ?_
  intro ex
  haveₛ⟨x,sat⟩ := (Formula.satisfies_exists_iff ..).mp ex
  exact h (fun i => (ρ.bound i).val) env ⟨x.val,x.property,ρ.push x,Fin.cases rfl (fun _ => rfl),sat⟩

end YesMetaZFC.SetTheory.LargeCardinal
