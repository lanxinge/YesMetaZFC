import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory

/-! # 商上有限参数关系的逐点解释
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ P i x a b r z t h H F p u : M.Domain}
variable {v w B J L Q U G N ξ K : M.Domain}

/-- 同时取像后的关系。在商的全部元素上解释目标公式，
把任意代表代回原结构时得到同一个正条件判定。 -/
def Eu_relation_d {l : Nat} (ω d L F J : M.Domain)
    (Φ Ψ : (Fin l → M.Domain) → Prop) : Prop :=
  ∀ {ps v : Fin l → M.Domain}, (∀ i, Rd_entry_d (ps i) (v i) J) → (Ψ v ↔ Eu_true_d ω d L F ps Φ)

private theoremₛ eu_push_l {M N : Structure.{u}} {r l : Nat} (R : M.Domain → N.Domain → Prop)
    (ρ : Env M r) (η : Env N r) (old : ∀ i, R (ρ.bound i) (η.bound i))
    (u : Fin l → M.Domain) (v : Fin l → N.Domain) (arg : ∀ i, R (u i) (v i)) :
    ∀ i, R ((rt_push_d ρ l u).bound i) ((rt_push_d η l v).bound i) := by
  induction l with
  | zero => exact old
  | succ l ih => exact Fin.cases (arg 0) (ih (fun i => u i.succ) (fun i => v i.succ) (fun i => arg i.succ))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
local_alias "M₁" => smdl_structure_l I (R := R) act.quot.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) act.quot.target.1.2.1

/-- 将带有限参数的一级可定义关系送出。参数取常值像，
自由实参则由给定名字在每个赋值点的取值给出。 -/
theoremₛ Eu_action_d.sigma_l {l : Nat} {Φ : (Fin l → M.Domain) → Prop}
    (test : Rs_def_d act.quot.source.model Φ) :
    ∃ Ψ, Rs_def_d act.quot.target Ψ ∧ Eu_relation_d ω d L F J Φ Ψ := by
  have uq := act.quot
  haveₛ⟨r,ρ,φ,s1,hc,read⟩ := test
  haveₛ⟨h,info⟩ := ew_tuple_l fun i => act.elementary.inject.1.2.2 _ (ρ.bound i).property
  haveₛ⟨names,diag⟩ := ew_tuple_l fun i => act.diagonal (info i).2
  haveₛ⟨t,ty⟩ := uq.target.1.2.1
  let η : Env M₂ r := ⟨fun i => ⟨h i,(info i).1⟩,fun _ => ⟨t,ty⟩⟩
  let Ψ := fun v : Fin l → M.Domain => ∃ u : Fin l → M₂.Domain,
    (∀ i, (u i).val = v i) ∧ Formula.satisfies (rt_push_d η l u) φ
  have good (u : Fin l → M₂.Domain) : Formula.satisfies (rt_push_d η l u) φ ↔ Ψ (fun i => (u i).val) := by
    refine ⟨fun yes => ⟨u,fun _ => rfl,yes⟩,?_⟩
    rintro ⟨v,same,yes⟩
    have eq : v = u := funext fun i => Subtype.ext (same i)
    exact eq ▸ yes
  refine ⟨Ψ,⟨r,η,φ,s1,hc,good⟩,?_⟩
  intro ps v vals
  let u : Fin l → M₂.Domain := fun i => ⟨v i,(uq.collapse.function.bound_l (vals i)).2⟩
  let γ : Env M r := ⟨names,fun _ => X⟩
  have bound := eu_push_l (fun a (b : M₂.Domain) => Rd_entry_d a b.val J) γ η (fun i => (diag i).1) ps u vals
  have agree := uq.agree_l Z bound s1 hc
  have line {e} (fe : Fn0_d L d e) (ok : ∀ ξ : Env M₁ (r+l),
      Ew_env_d d L (rt_push_d γ l ps).bound e (pr_env_l I (hs := uq.source.model) ξ) →
        (Formula.satisfies (rt_push_d η l u) φ ↔ Formula.satisfies ξ φ))
      (w : Fin l → M.Domain) (eval : ∀ i, Ew_value_d d L (ps i) e (w i)) : Ψ v ↔ Φ w := by
    have wx (i : Fin l) : M.mem (w i) X := by
      have node := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
      haveₛ⟨x,xx,_,same⟩ := node.value_l k fe
      exact same _ (eval i) ▸ xx
    let z : Fin l → M₁.Domain := fun i => ⟨w i,wx i⟩
    have point := eu_push_l (fun p (x : M₁.Domain) => Ew_value_d d L p e x.val) γ ρ
      (fun i => (diag i).2 e fe) ps z eval
    exact (good u).symm.trans ((ok (rt_push_d ρ l z) point).trans (read z))
  refine ⟨fun yes => Ew_big_d.mono_l agree fun _ fe ok w ev => (line fe ok w ev).mp yes,?_⟩
  intro pos
  haveₛ⟨e,fe,ok,hit⟩ := Ew_big_d.compatible_l Z uq.measures uq.source.omega agree pos
  haveₛ⟨w,all⟩ := ew_tuple_l fun i =>
    ((uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1).value_l k fe
  exact (line fe ok w (fun i => (all i).2.1)).mpr (hit w (fun i => (all i).2.1))

end YesMetaZFC.SetTheory.LargeCardinal
