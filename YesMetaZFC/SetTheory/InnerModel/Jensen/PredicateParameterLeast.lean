import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupport

/-! # 最小缺表参数及其高位见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω g P i y a b V z h H D q E Q T W ξ ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include Z hw ot

/-- 同一个缺表候选给出唯一的最小参数。 -/
theoremₛ rp_least_l (rt : M.mem ρ θ) (hp : Rp_param_d k ω θ ρ P) (miss : ¬ Rp_data_d D ρ P h) :
    ∃ Q, Rp_std_d k ω θ D ρ Q h ∧ (Q = P ∨ Op_lt_d Q P) ∧
      ∀ V, Rp_std_d k ω θ D ρ V h → V = Q := by
  obtainₛ W,pow := ⟪𝒫(θ)⟫
  obtainₛ E,read := ⟪q ∈ W | Rp_param_d(ω,θ,ρ,q) ∧ ¬ Rp_data_d(D,ρ,q,h)⟫ using I
  have mem q : M.mem q E ↔ Rp_param_d k ω θ ρ q ∧ ¬ Rp_data_d D ρ q h :=
    (read q).trans ⟨And.right,fun g => ⟨(pow _).mpr g.1.2.1,g⟩⟩
  have hit := (mem P).mpr ⟨hp,miss⟩
  haveₛ⟨Q,qe,least⟩ := op_least_l Z I hw ot ⟨P,hit⟩ fun q h =>
    ⟨((mem q).mp h).1.1,((mem q).mp h).1.2.1⟩
  haveₛ⟨hq,no⟩ := (mem Q).mp qe
  refine ⟨Q,⟨hq,.inr ⟨rt,no⟩,?_⟩,least _ hit,?_⟩
  · intro V hv lt
    apply Classical.byContradiction
    intro bad
    rcases least V ((mem _).mpr ⟨hv,bad⟩) with eq | first
    · exact Op_lt_d.irrefl_l (eq ▸ lt)
    exact lt.asymm_l k (fun _ hx => ot.mem (hq.2.1 _ hx)) first
  intro V std
  rcases std.2.1 with ⟨eq,_⟩ | ⟨_,out⟩
  · exact (KP.mem_irrefl_d k θ (eq ▸ rt)).elim
  rcases least V ((mem _).mpr ⟨std.1,out⟩) with eq | lt
  · exact eq.symm
  exact (no (std.2.2 _ hq lt)).elim

/-- 从任何缺表处，先最小化有限高参数，再最小化缺表的界。
较高坐标的真尾参数严格更小，因而自动给出坚实性见证。 -/
theoremₛ rp_solid_pair_l (rt : M.mem ρ θ) (hp : Rp_param_d k ω θ ρ P)
    (miss : ¬ Rp_data_d D ρ P h) :
    ∃ Q ξ, M.mem ξ θ ∧ M.MemberSubset ρ ξ ∧ Rp_param_d k ω θ ξ Q ∧
      (Q = P ∨ Op_lt_d Q P) ∧ ¬ Rp_data_d D ξ Q h ∧ Rp_solid_d D Q h ∧
      ∀ a, M.mem a ξ → M.MemberSubset ρ a → Rp_data_d D a Q h := by
  obtainₛ W,pow := ⟪𝒫(θ)⟫
  obtainₛ E,read := ⟪q ∈ W | ∃ a ∈ θ, ρ ⊆ a ∧ Rp_param_d(ω,θ,a,q) ∧ ¬ Rp_data_d(D,a,q,h)⟫ using I
  have pe := (read P).mpr ⟨(pow _).mpr hp.2.1,ρ,rt,fun _ h => h,hp,miss⟩
  haveₛ⟨Q,qe,least⟩ := op_least_l Z I hw ot ⟨P,pe⟩ fun q h => by
    haveₛ⟨_,_,_,_,hq,_⟩ := (read q).mp h
    exact ⟨hq.1,hq.2.1⟩
  haveₛ⟨_,a,at',ra,ha,out⟩ := (read Q).mp qe
  obtainₛ H,cut := ⟪b ∈ θ | ρ ⊆ b ∧ Rp_param_d(ω,θ,b,Q) ∧ ¬ Rp_data_d(D,b,Q,h)⟫ using I
  haveₛ⟨ξ,xh,min⟩ := KP.mem_minimal_exists_d k ⟨a,(cut a).mpr ⟨at',ra,ha,out⟩⟩
  haveₛ⟨xt,rx,hq,absent⟩ := (cut _).mp xh
  refine ⟨Q,ξ,xt,rx,hq,least _ pe,absent,?_,?_⟩
  · intro i iq
    haveₛ⟨T,tail⟩ := rp_tail_l Z Q i
    have sub : M.MemberSubset T Q := fun _ h => ((tail _).mp h).1
    have small : Rp_param_d k ω θ i T := ⟨ZF.finite_subset_l I Z hq.1 sub,
      fun _ h => hq.2.1 _ (sub _ h),fun _ h =>
        (ot.mem (hq.2.1 _ (sub _ h))).transitive _ ((tail _).mp h).2⟩
    refine ⟨T,tail,Classical.byContradiction fun no => ?_⟩
    have low : M.MemberSubset ρ i := fun _ h => hq.2.2 _ iq _ (rx _ h)
    have te := (read T).mpr ⟨(pow _).mpr small.2.1,i,hq.2.1 _ iq,low,small,no⟩
    rcases least T te with eq | ⟨y,yt,yq,_⟩
    · exact KP.mem_irrefl_d k i ((tail i).mp (eq ▸ iq)).2
    exact yq (sub _ yt)
  intro b bx rb
  have small : Rp_param_d k ω θ b Q := ⟨hq.1,hq.2.1,fun z zq =>
    (ot.mem (hq.2.1 _ zq)).transitive _ (hq.2.2 _ zq _ bx)⟩
  exact Classical.byContradiction fun no => min b ((cut _).mpr ⟨ot.transitive _ xt _ bx,rb,small,no⟩) bx

end YesMetaZFC.SetTheory.InnerModel
