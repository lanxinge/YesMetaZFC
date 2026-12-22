import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 带出现高度的扩张子谓词

片段记录 χ 以下的全部询问。单次询问的支撑只须低于片段的出现高度 γ，
不必低于 χ。两种界分别出现在定义的不同位置。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W ξ τ : M.Domain}

variable (l : M.Models KP) in
set_predicate Eg_star_d / eg_star_m (ω A B d b χ β F ξ γ a x) in M using l,l.1 :=
  ⟪d ∈ ξ ∧ ξ ∈ b ∧ γ ∈ β ∧
    ∃ T Q P, Ra_layer_d(A,ξ,T) ∧ Ra_layer_d(B,γ,Q) ∧ Eg_piece_d(ω,χ,F,T,P) ∧
      P ∈ Q ∧ x ∈ T ∧ (∃ n ∈ ω, Co_inj0_d(n,γ,a) ∧ Eg_arity_d(d,n,x)) ∧ Eg_hit_d(F,a,x)⟫

variable (hw : M.IsOmega ω) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d B β X) (ht : Ra_height_d β X)
    (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d C α Y)
    (same : Ra_agree_d χ X Y) (cl : M.MemberSubset χ L) (trace : Eg_trace_d ω d L X j F)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V) (hv : Ra_height_d b V)
    (agree : Ra_agree_d d V X)
include hw emb crit lim lx ht oy ly same cl trace lb lv hv agree

/-- 对原长度 β 内的合法询问，真值等价于有一份带两层高度的片段见证。 -/
theoremₛ Eg_trace_d.star_iff_l (nw : M.mem n ω) (inj : Co_inj0_d n β a)
    (xv : M.mem x V) (arity : Eg_arity_d d n x) :
    Eg_hit_d F a x ↔ ∃ ξ γ, Eg_star_d ω A B d b χ β F ξ γ a x := by
  constructor
  · intro hit
    obtain_dep ⟨ξ,T,ib,tv,layer,dt,xt⟩ := ja_layer_pair_l Z lb lv hv agree.index xv
    obtain_dep ⟨P,px,piece⟩ := trace.piece_l Z emb crit hw lim lx oy ly same same.index cl agree.sub agree.small tv
    have ax := rd_finite_seq_mem_l Z hw (ja_value_closed_l K lim.1 lx).1 crit.source nw
      (fn0_function_l k (inj.1.mono_target_l (fun i h => ((ht i).mp h).1)))
    obtain_dep ⟨γ,Q,gb,_,stage,pq,aq⟩ := ja_layer_pair_l Z lim lx ht px ax
    obtain_dep ⟨r,or',lq,hq⟩ := stage
    have to' := inj.1.retarget_l (C := γ) fun i y iy => (hq y).mpr
      ⟨(rd_entry_transitive_l (ja_value_trans_l K lq) aq iy).2,lim.1.mem (inj.1.bound_l iy).2⟩
    have ag : Co_inj0_d n γ a := (co_inj0_iff_l k).mpr
      ⟨fn0_function_l k to',((co_inj0_iff_l k).mp inj).2⟩
    obtain_dep ⟨t,ot,lt,hi⟩ := layer
    exact ⟨ξ,γ,(hi d).mpr ⟨dt,crit.ordinal⟩,ib,gb,T,Q,P,⟨t,ot,lt,hi⟩,
      ⟨r,or',lq,hq⟩,piece,pq,xt,⟨n,nw,ag,arity⟩,hit⟩
  · rintro ⟨ξ,γ,_,_,_,T,Q,P,_,_,_,_,_,_,hit⟩
    exact hit

end YesMetaZFC.SetTheory.LargeCardinal
