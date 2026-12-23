import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformCheck
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterUniform

/-! # 按低级单值名字划分成功阶段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S P i x a A z t h D q p v w α η B ξ : M.Domain}
variable {σ K l : M.Domain}

/-- 截至 η 的成功。低级理论的界 i 与命名三元组的有限序数集 P
同时取在 η 内；实际输入 x 及所问的高参数均无此限制。 -/
def Rst_seen_d (l : M.Models KP) (ω X D σ : M.Domain)
    (Φ Ψ : M.Domain → M.Domain → Prop) (η x : M.Domain) : Prop :=
  ∃ i, M.mem i η ∧ ∃ P, Finite_d (kp_pair_l l) ω P ∧ M.MemberSubset P η ∧
    ∃ a, KPair_d M a i P ∧ ∃ w, Rk_success_d X D σ Φ Ψ x a w

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable {l : M.Models KP}

theoremₛ Rst_seen_d.mono_l (sub : M.MemberSubset η ξ) (ok : Rst_seen_d l ω X D σ Φ Ψ η x) :
    Rst_seen_d l ω X D σ Φ Ψ ξ x := by
  haveₛ⟨i,ie,P,fin,low,rest⟩ := ok
  exact ⟨i,sub _ ie,P,fin,fun _ h => sub _ (low _ h),rest⟩

theoremₛ Rst_seen_d.sound_l (ok : Rst_seen_d l ω X D σ Φ Ψ η x) :
    ∃ w, Rg_input_d X D σ w ∧ Ψ w x := by
  haveₛ⟨_,_,_,_,_,_,_,w,_,yes,i,iv,_,_,_,_,_,q,qx,t,tx,hit,tag⟩ := ok
  exact ⟨w,⟨i,iv,q,qx,t,tx,hit,tag⟩,yes⟩

include Z

/-- 给定同一个极限界 η，实际查询界和见证的单值定义都在 η 内，
便已经在 η 阶段成功。 -/
theoremₛ Rg_input_d.at_stage_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (lim : M.IsLimitOrdinal η) (low : M.MemberSubset η X) (sub : M.MemberSubset η σ)
    (input : Rg_input_d X D η w) (term : Rp_term_d ω η hs g p w) (yes : Ψ w x) :
    Rst_seen_d k ω X D σ (Rp_value_d k hs g p) Ψ η x := by
  haveₛ⟨P,Px,fin,small,one⟩ := term.uniform_l Z hw oa lx hs cl lim low
  have wx := input.mem_l Z cl.1 low
  haveₛ⟨i,ie,q,qx,t,tx,hit,tag⟩ := input
  haveₛ⟨a,key⟩ := I.total i P
  exact ⟨i,ie,P,fin,small,a,key,w,wx,yes,i,sub _ ie,P,Px,key,(one w wx).mpr rfl,
    fun v vx => (one _ vx).mp,q,qx,t,tx,hit,tag⟩

/-- 单个合法输入的低级名字足以给出一个成功阶段。
有限支持连同实际界 i 在极限投射以下仍有严格上界。 -/
theoremₛ Rg_input_d.seen_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (lim : M.IsLimitOrdinal σ) (low : M.MemberSubset σ X)
    (input : Rg_input_d X D σ w) (term : Rp_term_d ω σ hs g p w) (yes : Ψ w x) :
    ∃ η, M.mem η σ ∧ Rst_seen_d k ω X D σ (Rp_value_d k hs g p) Ψ η x := by
  haveₛ⟨i,is',P,fin,sub,rest⟩ := input.at_stage_l Z hw oa lx hs cl lim low (fun _ h => h) term yes
  obtainₛ S,add := ⟪P ∪ {i}⟫
  have small : M.MemberSubset S σ := fun z h =>
    ((add _).mp h).elim (sub _) (fun eq => eq.symm ▸ is')
  haveₛ⟨η,es,cap,_⟩ := rp_support_bound_l Z hw lim (ZF.finite_insert_l I Z hw fin add) small
  exact ⟨η,es,i,cap _ ((add _).mpr (.inr rfl)),P,fin,fun _ h => cap _ ((add _).mpr (.inl h)),rest⟩

end YesMetaZFC.SetTheory.InnerModel
