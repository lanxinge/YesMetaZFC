import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchAcceptable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchCarrier
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleRival
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonReflection

/-! # 壳与末模型的全部公共参数通过同一载体的检验
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ f P i x δ A z t H q α β B B' : M.Domain}
variable {C Q T U W G N O m : M.Domain}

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

/-- 原枝未被收回时，所有公共参数都通过检验。不同参数的竞争枝及
可见部分可以不同，但树的行长上确界和共同载体都由树自身唯一决定。 -/
theoremₛ It_end_d.shared_l (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (accept : Ra_acceptable_d k P γ) :
    M.mem B N ∨ Itp_length_fault_d O R ∨
      ∃ δ C, Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧ Itp_length_order_d O R ∧
        (∃ B', It_branch_d α T B' ∧ B ≠ B') ∧ Itv_unbounded_d ω T O G R δ ∧
        Itv_common_d ω T O G R δ C ∧ Ek_tower_d ω δ C ∧ InnerModel.Ja_value_d P δ C ∧
        ((δ = γ ∧ C = Y) ∨ (M.mem δ γ ∧ M.mem C Y)) ∧
        ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x := by
  by_cases bn : M.mem B N
  · exact .inl bn
  right
  by_cases fault : Itp_length_fault_d O R
  · exact .inl fault
  have ordered := (tree.length_order_l CM models).resolve_left fault
  have branch := last.branch
  haveₛ⟨q,f,view⟩ := last.visible_l Z
  have test x (xn : M.mem x N) (xy : M.mem x Y) :
      ∃ B' δ C, It_branch_d α T B' ∧ B ≠ B' ∧ Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧
        Itv_unbounded_d ω T O G R δ ∧ Itv_common_d ω T O G R δ C ∧
        Ek_tower_d ω δ C ∧ Ek_check_d ω δ C x := by
    haveₛ⟨W,_,_,B',tc,_,diff,one,two⟩ := view.rival_l Z tree tr ne l solve an tn on gn branch bn xn xy
    haveₛ⟨δ,C,all,cf,cof,common,tower,pass⟩ :=
      (one.common_reflection_l CM tree models sel root lim lx acc two diff).resolve_left fault
    exact ⟨B',δ,C,two.1,diff,all,cf,cof,common,tower,pass x tc.2.1 tc.2.1⟩
  haveₛ⟨z,zero,zw⟩ := tree.omega.1.1
  have zn := tr _ an _ ((tree.diagram.model_domain _).mpr ⟨c,tree.root _ zero⟩)
  haveₛ⟨_,_,_,m,src⟩ := last.source.mem_l Z ⟨Y,S,last.model,last.transitive⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I m.1 last.model.1
  haveₛ⟨B',δ,C,other,diff,all,cf,cof,common,tower,_⟩ := test _ zn (last.transitive _ src.omega_mem _ zw)
  haveₛ⟨lc,_,place⟩ := common.terminal_l CM tree models sel ordered branch other diff all last.cone
    last.model last.transitive root lim lx acc last.source view og ly tower.limit cof accept
  refine .inr ⟨δ,C,all,cf,ordered,⟨B',other,diff⟩,cof,common,tower,lc,place,?_⟩
  intro x xn xy
  haveₛ⟨_,d,U,_,_,other',_,_,same,_,pass⟩ := test x xn xy
  obtain rfl := Z.1.eq_of_same_members d δ fun t => (other' t).trans (all t).symm
  exact same.unique_l Z.1 common ▸ pass

end YesMetaZFC.SetTheory.LargeCardinal
