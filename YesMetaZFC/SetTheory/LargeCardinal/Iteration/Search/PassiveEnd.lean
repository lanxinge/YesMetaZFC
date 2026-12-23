import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SharedParameters
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LengthUnion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PassiveObstruction

/-! # 末端回收、共同层上的分歧与首次新谓词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ f P i x b δ A z H D F u α β : M.Domain}
variable {B B' Q T U W G N P₀ θ O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (last : It_end_d Z ω α T O G B e Y S H)
include last
local_alias "kp" => ZF.models_kpi_l Z
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (an : M.mem α N) (tn : M.mem T N) (on : M.mem O N) (gn : M.mem G N)
include tr l solve an tn on gn
variable (keep : Ek_hull_d N) (rn : M.mem R N)
include keep rn

/-- 搜索失败时给出具体行的反例，或首个新元素的位置以及根谓词中的具体反例。
壳只需要预先收录原树、操作表和根谓词。 -/
theoremₛ It_end_d.passive_l (empty : ∀ x, ¬ M.mem x z)
    (pred : Itp_predicate_d α z O G A P₀) (ain : M.mem A N)
    (zf : Rd_entry_d z f H) (cf : Ra_cofinal_d Y f) (direct : Ra_fin_map_d k X A Y P f)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (accept : Ra_acceptable_d k P γ) (py : M.MemberSubset P Y) :
    M.mem B N ∨ Itc_fault_d k ω T O R P₀ ∨ Im_woodin_d Z ∨ (M.mem Y N ∧ M.mem P N) ∨
      ∃ δ C D, Itv_gap_d k ω T O G R P γ Y N δ C D ∧ Eg_obstruction_d k ω A β := by
  rcases last.shared_l CM tree models root lim lx acc sel tr ne l solve an tn on gn og ly accept with
    bn | fault | ⟨δ,C,all,_,ordered,⟨B',other,diff⟩,cof,common,tower,lc,_,pass⟩
  · exact .inl bn
  · exact .inr (.inl (fault.local_l CM tree models sel root lim lx acc empty pred))
  refine .inr ?_
  haveₛ⟨d,dn,total⟩ := itp_delta_mem_l k (rt_rd_closed_l tr ne l k) rn
  obtain rfl := Z.1.eq_of_same_members d δ fun x => (total x).trans (all x).symm
  by_cases pn : M.mem P N
  · rcases keep.predicate_l CM tr ne l tower dn pn lc with
      wd | ⟨_,b,U,F,_,_,bn,ob,_,lu,fn,fu,_,bad⟩
    · exact .inr (.inl wd)
    have short : M.mem γ b := by
      rcases KP.ordinal_trichotomy_l k og ob with eq | lt | gt
      · exact (bad (pass F fn (ja_value_unique_l kp (eq ▸ ly) lu ▸ fu))).elim
      · exact lt
      exact (bad (pass F fn (ja_value_mono_l kp (og.transitive _ gt) lu ly _ fu))).elim
    exact .inr (.inr (.inl ⟨rt_ja_value_mem_l Z tr ne l pn (tr _ bn _ short) ly,pn⟩))
  haveₛ⟨D,cut⟩ := ra_cut_exists_l k P C
  have cn := common.mem_l CM tree models sel ordered root lim lx acc last.branch other diff all cof
    tr ne l an on dn
  have za := (tree.diagram.model_domain _).mpr ⟨c,tree.root z empty⟩
  haveₛ⟨_,inside,table⟩ := itp_predicate_l k tr ne l an on gn za ain
  have pn₀ := table.unique_l Z.1 pred ▸ inside
  by_cases local' : M.mem D N
  · rcases keep.early_l CM tr ne l tower dn local' lc og ly accept py pn cut pass with wd | early
    · exact .inr (.inl wd)
    by_cases wd : Im_woodin_d Z
    · exact .inr (.inl wd)
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := early.data
    have base := first.root_l CM tower lc pass tr og lim lx acc cf direct last.transitive wd
    exact .inr (.inr (.inr ⟨d,C,D,⟨all,dn,cn,common,tower,lc,pn,cut,pass,early⟩,base⟩))
  haveₛ⟨x,xc,_,conflict⟩ := (common.conflict_l CM tree models root lim lx acc last sel ordered
    empty pred py zf cf direct other diff all tr ne l an pn₀ cn cut).resolve_left local'
  haveₛ⟨u,θ,W,level,split⟩ := conflict.split_l CM tree models sel ordered root lim lx acc empty pred
    last.branch other diff all tower.limit.1 cof common xc
  haveₛ⟨ξ,_,j,i,μ,L,F,W',E,row,bad⟩ := split.defect_l CM tree models sel (ordered.strict_l Z tree) root lim lx acc empty pred
  exact .inl (.inr ⟨ξ,j,i,μ,L,F,W',E,row,row.failure_l Z (.inl bad),.inl bad⟩)

end YesMetaZFC.SetTheory.LargeCardinal
