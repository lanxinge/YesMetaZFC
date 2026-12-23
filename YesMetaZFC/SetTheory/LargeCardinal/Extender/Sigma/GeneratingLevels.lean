import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeNonincrease

/-! # 生成参数在相邻投射上的两种用途
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d γ P i x y a b r A V n t h H D F : M.Domain}
variable {F' p v α m B J L Q s T U G ρ σ θ K C l : M.Domain}

/-- 在构造序可读的呈示中，允许用原次数的定义从投射层单值命名源元素。 -/
def Eu_span_d (l : M.Models KP) (ρ : M.Domain) (hs : Spred_d (kp_pair_l l) c X B R)
    (kind : Ru_kind M) : Prop :=
  ∃ C α γ T, M.IsOrdinal α ∧ InnerModel.Ja_value_d C α X ∧
    Rs_def_d hs (n := 2) (fun v => Ra_cut_d C (v 0) (v 1)) ∧
    M.IsLimitOrdinal γ ∧ InnerModel.Ja_value_d C γ T ∧ Ra_height_d ρ T ∧
    M.MemberSubset T X ∧ Ru_span_d hs kind T

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq
variable (succ : M.SuccessorOf n m) (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ))
include top

/-- 本次投射不超过用于定义代表的前一投射。 -/
theoremₛ Eu_quot_d.decreasing_l : M.MemberSubset ρ σ := by
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  exact uq.source.ready.2.layer.next_le_l Z uq.source.omega oa lx uq.source.model
    uq.source.amenable top.height top.prior.row top.layer.theory.unfold_l.2.1

include succ
/-- 末行自身的本级定义足以取得投射层上的统一生成关系。 -/
theoremₛ Eu_quot_d.span_l (gen : ρ = θ ∨
    ∃ p, M.mem p X ∧ Rp_gen_d ω ρ uq.source.model (.step θ m D σ) p) :
    Eu_span_d k ρ uq.source.model (.step θ m D σ) := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have high : Rth_above_d k ω c X θ ω n := by
    intro i h V v line
    rcases (succ i).mp h with lt | eq
    · exact stage.previous _ lt _ _ line
    obtain rfl := Z.1.eq_of_same_members i m eq
    obtain ⟨rfl,rfl⟩ := line.unique_l Z hw ot stage.layer.theory
    exact stage.layer.wide
  haveₛ⟨γ,T,lg,lt,height,tx⟩ := top.layer.theory.prefix_l Z hw oa lx ht uq.source.model
    uq.source.amenable old high top.layer.wide
  have span : Ru_span_d uq.source.model (.step θ m D σ) T := by
    rcases gen with eq | ⟨p,px,prog⟩
    · have le := ja_index_le_of_ordinals_l Z hw oa lg.1 lx lt
        (fun i ix oi => ((height _).mp (eq.symm ▸ (ht i).mpr ⟨ix,oi⟩)).1)
      have same := Z.1.eq_of_same_members T X fun i => ⟨tx i,ja_value_mono_l K le lx lt i⟩
      rw [same]
      exact ru_identity_l Z hw oa lx uq.source.model uq.source.ready
    have low : M.MemberSubset ρ T := fun _ h => ((height _).mp h).1
    have lim := height.nonempty_limit_l Z lg.1 lt (low _ top.layer.wide)
    exact prog.span_l Z hw oa lx uq.source.model uq.source.amenable px lim (fun _ h => tx _ (low _ h))
      (ja_value_closed_l K lg.1 lt).1 low
  exact ⟨_,_,γ,T,oa,lx,old,lg,lt,height,tx,span⟩

/-- 满高度或一级单值生成已足以同时提供选表所需的低级名字，
以及证明投射上界所需的原次数生成关系。 -/
theoremₛ Eu_quot_d.generate_l (gen : ρ = θ ∨ ∃ p, M.mem p X ∧ Ra_r1_gen_d k ω c X ρ p) :
    Eu_named_d k ω θ D σ uq.source.model ∧ Eu_span_d k ρ uq.source.model (.step θ m D σ) := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨_,xx⟩ := uq.source.model.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have rs := uq.decreasing_l Z top
  refine ⟨uq.named_l Z ?_,uq.span_l Z succ top ?_⟩
  · rcases gen with eq | ⟨p,px,prog⟩
    · exact .inl (Z.1.eq_of_same_members σ θ fun i =>
        ⟨stage.layer.theory.unfold_l.2.1.sub_l ot i,fun h => rs i (eq.symm ▸ h)⟩)
    refine .inr ⟨p,px,fun y yx => ?_⟩
    haveₛ⟨a,l,F',r,i,t,s,code,iw,tw,fn,read⟩ := prog _ yx
    exact ⟨a,l,F',r,i,t,s,code,iw,tw,fn.mono_target_l I rs,read⟩
  exact gen.imp_right fun ⟨p,px,h⟩ =>
    ⟨p,px,h.top_l Z hw oa lx uq.source.model uq.source.amenable top px⟩

end YesMetaZFC.SetTheory.LargeCardinal
