import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenablePair

/-! # 可截取谓词的一阶闭包与短 club

旧层高度为 ν，层内能用 κ 编号每个小于 ν 的序数。
只要添加一种可截取的解释谓词后能定义一个新 κ 子集，就有短 club。
反向用于高层理论在 ν 处的截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
  (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
  (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
include hw lim lu ht kn num

theoremₛ Ra_def_subset_d.club_l (hs : Spred_d I c U B R) (cl : Ra_closed_d B U)
    (h : Ra_def_subset_d I ω c U κ W) (out : ¬ M.mem W U) :
    ∃ C, Ra_approach_d k κ ν U C := by
  have sub : M.MemberSubset ν U := fun x h => ((ht _).mp h).1
  obtain_dep ⟨n,D,ρ,drop⟩ := h.project_l Z hw lim.1 (ja_value_trans_l K lu) cl.1 sub hs kn out
  rcases drop.club_or_cut_l Z hw hs lim lu ht kn num with club | ⟨_,Y,yu,P,cut,miss⟩
  · exact club
  · exact (miss (cl.2 Y yu P cut)).elim

/-- 把 B 接到新行。若没有短 club，则即使走到这个新后继也不会增加 κ 子集。 -/
theoremₛ Ra_closed_d.expand_l (bx : M.MemberSubset B U) (cl : Ra_closed_d B U) :
    ∃ P b Y, Ja_value_d P ν U ∧ M.SuccessorOf b ν ∧ Ja_step_d P U Y ∧ Ja_value_d P b Y ∧
      M.mem B Y ∧ ((∃ C, Ra_approach_d k κ ν U C) ∨ Ra_power_cut_d P ν U κ b Y) := by
  have ku := ((ht κ).mp kn).1
  have out : ¬ M.mem ν U := fun h => KP.mem_irrefl_d k ν ((ht _).mpr ⟨h,lim.1⟩)
  obtain_dep ⟨H,pair⟩ := ra_pair_pred_l Z U A B
  have hu : M.MemberSubset H U := fun z h => ((pair z).mp h).1
  obtain_dep ⟨P,app⟩ := ra_append_exists_l Z U H ν
  have lp := pair.level_l Z lim.1 lu out app
  obtain_dep ⟨b,ob,nb⟩ := KP.ordinal_successor_l k lim.1
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K P b
  have step := ja_successor_l K lim.1 nb lp ly
  have ⟨_,sub,uy⟩ := ja_step_spec_l K step
  have hy := app.mem_l Z out pair.tags_l lim.1 lp ht hu step
  refine ⟨P,b,Y,lp,nb,step,ly,pair.right_l Z ob ly uy hy cl.1 bx,?_⟩
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  obtain_dep ⟨e,S,hs⟩ := spred_exists_l I Z ⟨κ,ku⟩ hu
  have amen := pair.closed_l Z lim.1 lu cl
  refine .inr ⟨ob,fun x h => (nb x).mpr (.inl h),ly,?_⟩
  intro W wy wk
  have defW := (app.def_iff_l Z out pair.tags_l hw lim.1 lp ht hs step (sub _ ku)
    (ja_value_trans_l K lu κ ku) wk).mp wy
  exact Classical.byContradiction fun miss => yes (defW.club_l Z hw lim lu ht kn num hs amen miss)

/-- 小域可以是任一旧集合。用包住它的传递集的编号降回 κ。 -/
theoremₛ Ra_def_subset_d.separate_or_club_l (hs : Spred_d I c U B R) (cl : Ra_closed_d B U)
    (du : M.mem D U) (h : Ra_def_subset_d I ω c U D W) (miss : ¬ M.mem W U) :
    ∃ C, Ra_approach_d k κ ν U C := by
  obtain_dep ⟨P,b,Y,lp,_,step,ly,by',alt⟩ := cl.expand_l Z hw lim lu ht kn num hs.2.1
  rcases alt with club | cut
  · exact club
  have ⟨_,sub,uy⟩ := ja_step_spec_l K step
  have ry := ja_rel_mem_l Z cut.ordinal ly uy by' hs
  have wy := h.mem_l Z hw cut.ordinal ly uy ry (sub D du) (ja_value_trans_l K lu D du) hs.1
  obtain_dep ⟨T,f,_,tr,dt,fu,inj⟩ := ja_container_l Z hw lim lu ht kn num du
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := h
  exact (miss (cut.subset_l Z lim.1 lp ((ht κ).mp kn).1 fu inj wy
    (fun z wz => tr D dt z ((read z).mp wz).1))).elim

/-- 在没有该种 club 时，任意高参数的一张低级主码在任一旧集合上都满足内部分离。 -/
theoremₛ Rth_level_d.closed_master_l (ot : M.IsOrdinal θ) (oa : M.IsOrdinal α) (lx : Ja_value_d V α X)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (lev : Rth_level_d k ω c X θ n D ρ) (nr : M.MemberSubset ν ρ) (px : M.mem p X) :
    ∃ T e S, Rth_table_d k ω c X θ n ν p T ∧ Ra_closed_d T U ∧ Spred_d I e U T S ∧
      ((∃ C, Ra_approach_d k κ ν U C) ∨
        ∀ E, M.mem E U → ∀ W, Ra_def_subset_d I ω e U E W → M.mem W U) := by
  obtain_dep ⟨T,tab,sub,cl⟩ := lev.master_l Z hw ot oa lx lim lu ht kn num ux old nr px
  obtain_dep ⟨e,S,hs⟩ := spred_exists_l I Z ⟨κ,((ht κ).mp kn).1⟩ sub
  refine ⟨T,e,S,tab,cl,hs,?_⟩
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  · exact .inr fun E eu W defW => Classical.byContradiction fun out =>
      yes (defW.separate_or_club_l Z hw lim lu ht kn num hs cl eu out)

end YesMetaZFC.SetTheory.InnerModel
