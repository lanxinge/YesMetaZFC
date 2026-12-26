import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeBase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFirst
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeCardinal

/-! # 首次缺表以前的各级投射层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d P i x r A V n h D v α β m E B G ρ σ : M.Domain}
variable {τ θ K : M.Domain}

/-- 低级纯理论及其真实投射层。极限层号使任意两份低实参和
容纳二者全部条目的集合可以同时在更早的一层内取到。 -/
structure Rg_level_d (l : M.Models KP) (ω c X θ n D σ : M.Domain) : Prop where
  theory : Rth_level_d l ω c X θ n D σ
  wide : M.mem ω σ
  initial : ∃ A β V, M.IsLimitOrdinal β ∧ Ja_value_d A β V ∧ Ra_height_d σ V ∧ M.MemberSubset V X

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 之前各行和本行的投射都高于 ω 时，构造本行的真实投射层。 -/
theoremₛ Rth_level_d.prefix_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ht : Ra_height_d θ X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (earlier : Rth_above_d k ω c X θ ω m) (ws : M.mem ω σ)
    (lev : Rth_level_d k ω c X θ m D σ) :
    (σ = θ ∨ Ra_card_d σ X) ∧ ∃ β V, M.IsLimitOrdinal β ∧ Ja_value_d A β V ∧ Ra_height_d σ V ∧ M.MemberSubset V X := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨τ,pr,_⟩ := ra_pr1_exists_l Z hw hs (ja_value_trans_l K lx)
  have sub : M.MemberSubset σ τ := by
    rcases lev.unfold_l.2.2 with ⟨empty,_⟩ | ⟨i,im,P,r,_,prev,next⟩
    · have first := lev.first_l Z hw oa lx hs cl ht old empty ws
      exact first.unique_l k pr ▸ fun _ h => h
    have wr := earlier _ im _ _ prev
    have rx : M.MemberSubset r X := fun _ h => ((ht _).mp (prev.unfold_l.2.1.sub_l ot _ h)).1
    haveₛ⟨_,_,input,_⟩ := prev.input_l Z hw ot wr xx
    exact next.first_bound_l Z hw oa lx hs cl rx input ot pr lev.unfold_l.2.1
  exact lev.initial_l Z hw oa lx ht hs ws cl old pr sub

theoremₛ Rth_level_d.layer_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ht : Ra_height_d θ X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (earlier : Rth_above_d k ω c X θ ω m) (ws : M.mem ω σ)
    (lev : Rth_level_d k ω c X θ m D σ) :
    Rg_level_d k ω c X θ m D σ :=
  ⟨lev,ws,A,(lev.prefix_l Z hw oa lx ht hs cl old earlier ws).2⟩

end YesMetaZFC.SetTheory.InnerModel
