import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFullness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious

/-! # 作用次数本身的理论行
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i x A V n h D v w α m E B T G ρ σ : M.Domain}
variable {τ θ K : M.Domain}

/-- 代表函数使用的那一行理论及其投射。一级与更高次数在此具有相同的截面运算。 -/
structure Ru_top_d (l : M.Models KP) (ω c X θ d n D σ : M.Domain) (g : Ru_kind M) : Prop where
  height : Ra_height_d θ X
  layer : Rg_level_d l ω c X θ n D σ
  prior : Rk_prev_d l ω c X θ D g
  low : M.mem d σ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
include ht old

theoremₛ Ra_pr1_d.top_l (pr : Ra_pr1_d k ω c X σ) (ws : M.mem ω σ) (ds : M.mem d σ) :
    ∃ n D, Num_d 0 n ∧ Ru_top_d k ω c X θ d n D σ .one := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨n,zero,nw⟩ := hw.1.1
  haveₛ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot c X n nw
  obtain rfl := lev.first_eq_l Z hw oa lx hs cl old pr ws ht zero
  have high : Rth_above_d k ω c X θ ω n := fun i h => (zero i h).elim
  exact ⟨n,D,zero,ht,lev.layer_l Z hw oa lx ht hs cl old high ws,⟨⟨_,pr,ws⟩,lev.zero_l zero⟩,ds⟩

/-- 从给代表提供见证的第 m 行走到真正读出代表真值的第 m+1 行。
在 d 处已有的所有表给出 d 严格低于这一行投射。 -/
theoremₛ Rg_stage_d.top_l (stage : Rg_stage_d k ω c X θ m D σ d)
    (dt : M.mem d θ) (wd : M.MemberSubset ω d) :
    ∃ n E ρ, M.SuccessorOf n m ∧ Ru_top_d k ω c X θ d n E ρ (.step θ m D σ) := by
  have layer := stage.layer
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  haveₛ⟨n,succ,nw⟩ := hw.1.2 _ layer.theory.unfold_l.1
  haveₛ⟨E,ρ,lev⟩ := rth_level_exists_l Z hw ot c X n nw
  haveₛ⟨T,τ,prev,next⟩ := lev.prev_l hw succ
  obtain ⟨rfl,rfl⟩ := prev.unique_l Z hw ot layer.theory
  haveₛ⟨G,other,full⟩ := stage.next
  obtain rfl := Z.1.eq_of_same_members G E (fun w => (other w).trans (next w).symm)
  have dr := lev.above_full_l Z hw oa lx ht wx dt full
  have ord := lev.unfold_l.2.1.ordinal_l ot
  have wr := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) (ot.mem dt) wd ord.transitive dr
  have high : Rth_above_d k ω c X θ ω n := by
    intro i h V v line
    rcases (succ i).mp h with lt | eq
    · exact stage.previous _ lt _ _ line
    obtain rfl := Z.1.eq_of_same_members i m eq
    obtain ⟨rfl,rfl⟩ := line.unique_l Z hw ot layer.theory
    exact layer.wide
  have ready : Rg_stage_d k ω c X θ m T τ ω := ⟨layer,stage.previous,G,next,lev.unfold_l.2.1.2 _ wr⟩
  exact ⟨n,G,ρ,succ,ht,lev.layer_l Z hw oa lx ht hs cl old high wr,⟨⟨ht,ready⟩,next⟩,dr⟩

end YesMetaZFC.SetTheory.InnerModel
