import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRepresentations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerLos
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations

/-! # 严格低级的纯参数公式与任意名字
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P i x a b r A n h H D F u : M.Domain}
variable {v β χ m E B J L Q U G ρ σ ν θ K l : M.Domain}

/-- 给定低级语言中的参数公式，允许任意三个名字同时变化。 -/
def Eu_pure_d {I : kpair_convention_l.Interpretation M} (ω d L F J : M.Domain)
    (hs : Spred_d I c X B R) (ht : Spred_d I b Y U S) (g r : Ru_kind M) : Prop :=
  ∀ φ : Formula 1 3, Pr_sigma1_d φ → φ.FreeClosed →
    Eu_relation_d (l := 3) ω d L F J (fun v => Rp_instance_d hs g φ (v 0) (v 1) (v 2))
      (fun v => Rp_instance_d ht r φ (v 0) (v 1) (v 2))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
section
variable {kind : Ru_kind M} (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include uq

/-- 只需在实际赋值上核对两边的公式。 -/
theoremₛ Eu_quot_d.rephrase_l {l : Nat} {Φ Ψ χ ψ : (Fin l → M.Domain) → Prop}
    (same : Eu_relation_d ω d L F J Φ Ψ)
    (src : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ χ v))
    (dst : ∀ v, (∀ i, M.mem (v i) Y) → (Ψ v ↔ ψ v)) : Eu_relation_d ω d L F J χ ψ := by
  intro ps v vals
  have ok i := (uq.collapse.function.bound_l (vals i)).2
  have inside {e} (fe : Fn0_d L d e) {u : Fin l → M.Domain}
      (eval : ∀ i, Ew_value_d d L (ps i) e (u i)) (i : Fin l) : M.mem (u i) X := by
    have node := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
    haveₛ⟨x,xx,_,one⟩ := node.value_l k fe
    exact one _ (eval i) ▸ xx
  exact (dst v ok).symm.trans ((same vals).trans
    ⟨fun h => Ew_big_d.mono_l h fun _ fe a u ev => (src u (inside fe ev)).mp (a u ev),
      fun h => Ew_big_d.mono_l h fun _ fe a u ev => (src u (inside fe ev)).mpr (a u ev)⟩)

include Z
theoremₛ Eu_quot_d.pure_one_l : Eu_pure_d ω d L F J uq.source.model uq.target .one .one := by
  intro φ pr hc ps vs vals
  refine uq.rephrase_l Z (χ := fun v => Rp_instance_d uq.source.model .one φ (v 0) (v 1) (v 2))
    (ψ := fun v => Rp_instance_d uq.target .one φ (v 0) (v 1) (v 2))
    (Φ := Rs_sat_d uq.source.model φ) (Ψ := Rs_sat_d uq.target φ)
    (fun {_ _} vals => uq.sat_l Z pr hc vals) ?_ ?_ vals
  all_goals
    intro v inside
    rw [rp_one_l (inside 2)]
    have eq : (fun i : Fin 3 => [v 0,v 1,v 2].get i) = v := by rowₛ
    rw [eq]
end

variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

theoremₛ Eu_action_d.pure_lower_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (lt : M.mem n m)
    (dst : Rth_level_d k ω b Y β n E ν) :
    Eu_pure_d ω d L F J act.quot.source.model act.quot.target (.step θ n A ρ) (.step β n E ν) := by
  intro φ pr hc ps vs vals
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have low : M.MemberSubset ρ X := fun _ h => ((uq.source.ready.1 _).mp (lev.unfold_l.2.1.sub_l ot _ h)).1
  have om := uq.source.omega.members_areOrdinals k _ uq.source.ready.2.layer.theory.unfold_l.1
  have sub := (act.image_l Z ht lev (om.transitive _ lt) dst).sub
  haveₛ⟨ψ,s1,cl,read⟩ := rp_block_l Z pr hc
  refine uq.rephrase_l Z (χ := fun v => Rp_instance_d uq.source.model (.step θ n A ρ) φ (v 0) (v 1) (v 2))
    (ψ := fun v => Rp_instance_d uq.target (.step β n E ν) φ (v 0) (v 1) (v 2))
    (Φ := Rg_block_d uq.source.model A ρ ψ) (Ψ := Rg_block_d uq.target E ν ψ)
    (fun {_ _} vals => act.lower_los_l Z ht lev dst s1 cl lt vals) ?_ ?_ vals
  · intro v inside
    have eq : (fun i : Fin 3 => [v 0,v 1,v 2].get i) = v := by rowₛ
    exact eq ▸ read (θ := θ) (m := n) (D := A) uq.source.model (ja_value_trans_l K lx)
      uq.source.amenable.1 low _ _ _ (inside 0) (inside 1) (inside 2)
  intro v inside
  have eq : (fun i : Fin 3 => [v 0,v 1,v 2].get i) = v := by rowₛ
  exact eq ▸ read (θ := β) (m := n) (D := E) uq.target uq.collapse.transitive (uq.level_l Z).2.1
    sub _ _ _ (inside 0) (inside 1) (inside 2)

end YesMetaZFC.SetTheory.LargeCardinal
