import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PassiveEnd
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LowPredicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedHereditary

/-! # 分支未回收时末谓词的实际移动
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ g P i x a b δ A V z h H D : M.Domain}
variable {D' F α β E B B' L Q T W G N Q' j₀ O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itp_tree_d Z ω c α T O G R)
include stage
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
variable (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (an : M.mem α N) (tn : M.mem T N) (on : M.mem O N) (gn : M.mem G N)
include tr l solve an tn on gn
variable (keep : Ek_hull_d N) (rn : M.mem R N) (ain : M.mem A N)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (gen : Ra_generated_d k ω D V d a) (wf : It_wf_branch_d Z ω α T O G B) (jb : M.mem j B)
include keep rn ain step gen wf jb

/-- 若两种回收均未成功，末谓词不属于壳且根谓词已经给出反例。特别是源谓词本身属于
该站时，实际极限图移动了它，但固定临界点以下所有序数。 -/
theoremₛ It_wf_branch_d.moved_l :
    M.mem B N ∨ Itc_fault_d k ω T O R P ∨ Im_woodin_d Z ∨
    Eg_obstruction_d k ω A β ∧ ∃ e Y S H B' g, It_end_d Z ω α T O G B e Y S H ∧ Rd_entry_d i g H ∧
      Ra_level_d D V ∧ Spred_s1_emb_d I V D Y B' g ∧ (∀ x, M.mem x d → Rd_entry_d x x g) ∧
      (∃ γ δ C D', M.IsOrdinal γ ∧ InnerModel.Ja_value_d B' γ Y ∧ Ra_acceptable_d k B' γ ∧
        Itv_gap_d k ω T O G R B' γ Y N δ C D') ∧
      (M.mem D V → Rd_entry_d D B' g ∧ D ≠ B') := by
  haveₛ⟨e,Y,S,H,B',γ,j₀,g,last,sub,og,ly,accept,zj,cf,direct,lv,ig,co,_,emb,short⟩ :=
    wf.recover_l CM stage root lim lx acc empty pred step gen jb
  have tree := stage.tree
  have models := stage.models
  have sel := stage.selected
  rcases tree.length_order_l CM models with fault | ordered
  · exact .inr (.inl (fault.local_l CM tree models sel root lim lx acc empty pred))
  rcases last.passive_l CM tree models root lim lx acc sel tr ne l solve an tn on gn keep rn
      empty pred ain zj cf direct og ly accept sub with bn | fault | wd | ⟨yn,dn⟩ | ⟨δ,C,D',gap,bad⟩
  · exact .inl bn
  · exact .inr (.inl fault)
  · exact .inr (.inr (.inl wd))
  · exact .inl (short N tr ne l solve an tn on gn ain yn dn).2
  have fix := step.end_fixed_l CM tree models sel ordered last jb ig
  refine .inr (.inr (.inr ⟨bad,e,Y,S,H,B',g,last,ig,lv,emb,fix,⟨γ,δ,C,D',og,ly,accept,gap⟩,?_⟩))
  intro dv
  haveₛ⟨b,Q',ib,mv,tv⟩ := step.source.model_l Z tree.diagram models
    (last.branch.subset _ ((last.cone.domain _).mpr ⟨g,ig⟩))
  have vn := (mv.1.1.mem_l M tr (rd_entry_transitive_l tr on ib).2).1
  haveₛ⟨_,_,_,_,sv,sy,map⟩ := emb
  exact ⟨map.s0_l.predicate_image_l Z sv sy tv last.transitive (lv.closed_l (ZF.models_kpi_l Z)) co sub dv,
    fun eq => gap.missing (eq ▸ tr _ vn _ dv)⟩

end YesMetaZFC.SetTheory.LargeCardinal
