import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.PreviousBasis

/-! # 无下降后继复制保持下一步的全部条件
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' δ A n h D D' F F' q p α β μ : M.Domain}
variable {E E' B B' L s c' U U' A' ρ σ τ S' π θ L' α' R' K l e' j' : M.Domain}
variable {μ' : M.Domain}

/-- 无下降复制在一个站上需要保留的记录。末行的生成参数只取源侧的一个。
前一行可以由参数生成，也可以达到全高度。 -/
structure Ilc_stage_d (l : M.Models KP) (ω n θ β p π : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (sy : Spred_d (kp_pair_l l) e Y B S) : Prop where
  source : Ra_height_d θ X
  target : Ra_height_d β Y
  map : Ra_delta_map_d l X Y π
  previous : Ilc_basis_d l ω θ n sx
  previous' : Ilc_basis_d l ω β n sy
  parameter : M.mem p X
  data : ∃ E ρ E' σ, Rth_level_d l ω c X θ n E ρ ∧ Rth_level_d l ω e Y β n E' σ ∧
    Rth_lift_d π E ρ E' σ ∧ Rp_row_gen_d l ω θ n ρ sx p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    (su : Spred_d I c' U A' R') (sv : Spred_d I e' U' B' S')
    (src : Ili_action_d k ω θ n c X A R d L F U c' A' R' j)
    (dst : Ili_action_d k ω β n e Y B S δ L' F' U' e' B' S' j')
include Z su sv src dst

/-- 一对实际后继作用给出下一个可继续复制的站。新站的表、投射与
生成性都从本次作用算出，下一步不必再次输入它们。 -/
theoremₛ Ilc_stage_d.advance_l (stage : Ilc_stage_d k ω n θ β p π sx sy)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s) :
    ∃ α α' τ q, Ej_copy_d k ω L L' π s j j' τ su sv ∧ Rd_entry_d p q j ∧
      Ild_degree_d k ω n θ α j sx su ∧ Ilc_stage_d k ω n α α' q τ su sv := by
  haveₛ⟨E,ρ,E',σ,lev,out,lift,gen⟩ := stage.data
  haveₛ⟨_,_,_,_,_,_,_,act⟩ := id src
  haveₛ⟨_,_,_,_,_,_,_,other⟩ := id dst
  have hw := act.quot.source.omega
  have tu := act.quot.collapse.transitive
  have tv := other.quot.collapse.transitive
  haveₛ⟨α,oa,hu⟩ := KP.ordinal_part_l k tu
  haveₛ⟨α',ob,hv⟩ := KP.ordinal_part_l k tv
  haveₛ⟨D,μ,low⟩ := rth_level_exists_l Z hw oa c' U n lev.unfold_l.1
  haveₛ⟨D',μ',upper⟩ := rth_level_exists_l Z hw ob e' U' n lev.unfold_l.1
  haveₛ⟨first,prev⟩ := src.basis_l Z sx su stage.source hu stage.previous
  haveₛ⟨second,next⟩ := dst.basis_l Z sy sv stage.target hv stage.previous'
  haveₛ⟨τ,copy,answer⟩ := src.step_l Z sx sy su sv dst stage.source stage.target lev out
    stage.map dd sub lift inj push hu hv low upper stage.parameter gen
  have done := answer.resolve_right fun h => h.elim first second
  haveₛ⟨q,qu,pq,carry⟩ := done.parameter
  have emb : Spred_s1_emb_d I U A' U' B' τ := ⟨c',R',e',S',su,sv,copy.first⟩
  exact ⟨α,α',τ,q,copy,pq,done.degree,hu,hv,emb.bounded_l k tu tv,prev,next,qu,
    D,μ,D',μ',low,upper,done.truth,carry⟩

end YesMetaZFC.SetTheory.LargeCardinal
