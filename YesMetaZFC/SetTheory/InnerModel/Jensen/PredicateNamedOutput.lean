import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermObstruction

/-! # 一个有名字的成功见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c j i a h D p u m L s G ρ σ θ K z τ : M.Domain}
variable {v q y n w l κ : M.Domain}

variable (l : M.Models KP) in
/-- 单值程序在 y 处有一次成功。若它查询了真低投射上的前行整表，
只要求这一次用到的三元组在参数 h 处有名字。 -/
set_predicate Rpi_named_d / rpi_named_m (ω c X θ n κ p h y) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ a i s, Rp_key_d(ω,κ,a,i,s) ∧
    (∀ z ∈ X, ((∃ v ∈ X, Rpi_default_d(ω,c,X,θ,n,p,v) ∧ Ssk_wit_d(ω,c,X,v,a,i,s,z)) ↔
      Formula.satisfies_extensionalEq_iff_eq(z,y))) ∧
    ∃ u ∈ X, Rpi_default_d(ω,c,X,θ,n,p,u) ∧ Ssk_wit_d(ω,c,X,u,a,i,s,y) ∧
      ∀ m ∈ n, KP.succ0_sat_l(n,m) → ∀ D, ∀ σ ∈ θ, Rth_level_d(ω,c,X,θ,m,D,σ) →
        ∀ w, Rg_input_d(X,D,σ,w) → kpair0_sat_l(u,p,w) → Rpi_term_d(ω,c,X,θ,m,σ,h,w)⟫

theoremₛ Rpi_named_d.term_l {l : M.Models KP} (hit : Rpi_named_d l ω c X θ n κ p h y) :
    Rpi_term_d l ω c X θ n κ p y := by
  haveₛ⟨a,i,s,key,one,_⟩ := hit
  exact ⟨a,i,s,key,one⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 若全部合法输入都有名字，则可固定 h，令每个单值命中的输出都有带名字的见证。
若前行达到全高，则 h 不会被用到。 -/
theoremₛ Rpi_inputs_d.named_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n G ρ) (inputs : Rpi_inputs_d k ω c X θ n)
    (px : M.mem p X) : ∃ h, M.mem h X ∧ ∀ y, M.mem y X →
      Rpi_term_d k ω c X θ n κ p y → Rpi_named_d k ω c X θ n κ p h y := by
  obtain ⟨h,hx,use⟩ : ∃ h, M.mem h X ∧ ∀ m, M.mem m n → M.SuccessorOf n m →
      ∀ D σ, M.mem σ θ → Rth_level_d k ω c X θ m D σ →
        ∀ w, Rg_input_d X D σ w → Rpi_term_d k ω c X θ m σ h w := by
    rcases lev.unfold_l.2.2 with ⟨zero,_⟩ | ⟨m,mn,D,σ,step,prev,_⟩
    · exact ⟨p,px,fun i bound => (zero _ bound).elim⟩
    have pick : ∃ h, M.mem h X ∧ (M.mem σ θ → ∀ w, Rg_input_d X D σ w →
        Rpi_term_d k ω c X θ m σ h w) := by
      rcases inputs _ mn step _ _ prev with eq | ⟨q,qx,all⟩
      · exact ⟨p,px,fun st => (KP.mem_irrefl_d k θ (eq ▸ st)).elim⟩
      exact ⟨q,qx,fun _ => all⟩
    haveₛ⟨h,hx,all⟩ := pick
    refine ⟨h,hx,?_⟩
    intro j _ sj L τ tt other
    obtain rfl := step.predecessor_eq Z.1 (hw.members_areOrdinals k _ prev.unfold_l.1) sj
    obtain ⟨rfl,rfl⟩ := prev.unique_l Z hw ot other
    exact all tt
  refine ⟨h,hx,?_⟩
  rintro y yx ⟨a,i,s,key,one⟩
  haveₛ⟨u,ux,tag,yes⟩ := (one y yx).mpr rfl
  exact ⟨a,i,s,key,one,u,ux,tag,yes,fun m mn step D σ st prev w hit _ =>
    use m mn step D σ st prev w hit⟩

end YesMetaZFC.SetTheory.InnerModel
