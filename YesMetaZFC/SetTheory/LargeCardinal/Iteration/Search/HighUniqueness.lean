import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HighReturn
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionHull

/-! # 由壳内高度界排除高分支的歧义
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ P P' i x δ A t h H D F p w α : M.Domain}
variable {β B B' C J L Q T U W G N Y' H' X₀ J' θ L' O X₁ Q₀ Q₁ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (keep : Ek_hull_d N)
include tr l keep

/-- 两条候选枝的可见部分可以不同。只要二者包含同一段足够高的 Jensen 层，
该层含共同载体，就在其中取到反射反例。高度只按壳内基数计算。 -/
theoremₛ Itb_match_d.high_unique_l (all : Itp_delta_d R δ)
    (common : Itv_common_d ω T O G R δ C)
    (ob : M.IsOrdinal γ) (lev : InnerModel.Ja_value_d D γ W) (cw : M.mem C W)
    (nw : Nonempty {x // M.mem x W}) (kp : (rt_model_l W nw).Models KP)
    (sep : Sep_schema_d (rt_model_l W nw)) (wn : M.MemberSubset W N)
    (card : Ra_card_d θ N) (dt : M.mem δ θ) (sub : M.MemberSubset θ W)
    (wy : M.MemberSubset W Y) (wy' : M.MemberSubset W Y')
    (one : Itb_match_d α T J O G X₀ Y P Q₀ L H B)
    (two : Itb_match_d α T J' O G X₁ Y' P' Q₁ L' H' B') :
    B = B' ∨ Itp_length_fault_d O R ∨ Im_woodin_d Z := by
  by_cases eq : B = B'
  · exact .inl eq
  right
  rcases one.common_reflection_l CM tree models sel root lim lx acc two eq
    with fault | ⟨d,U,total,_,_,base,tower,pass⟩
  · exact .inl fault
  obtain rfl := Z.1.eq_of_same_members d δ fun x => (total x).trans (all x).symm
  obtain rfl := base.unique_l Z.1 common
  rcases keep.available_l CM tr ne l with inner | ⟨_,bounds⟩
  · exact .inr inner
  let S := rt_model_l N ne
  have wd := tower.omega_lt_l k
  let w : S.Domain := ⟨ω,tr _ (tr _ card.1 _ dt) _ wd⟩
  have hw := rt_omega_l tr ne Z.1 w tree.omega
  haveₛ⟨F,fw,_,reject⟩ := (bounds _ card).visible_l l Z Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne) hw tower dt ob lev cw nw kp sep sub
    (fun x xw => ⟨⟨x,wn x xw⟩,rfl⟩)
  exact (reject (pass _ (wy _ fw) (wy' _ fw))).elim

/-- 对指定的可见初段本身作搜索。两个解都必须覆盖它，故直接应用
高分支唯一性。用删点核投影收回分支，不要求整个候选商良基。 -/
theoremₛ Itb_match_d.high_recover_l (solve : Lr_choices_d N)
    (all : Itp_delta_d R δ) (common : Itv_common_d ω T O G R δ C)
    (ob : M.IsOrdinal γ) (lev : InnerModel.Ja_value_d D γ Y) (cy : M.mem C Y)
    (ny : Nonempty {x // M.mem x Y}) (kp : (rt_model_l Y ny).Models KP)
    (sep : Sep_schema_d (rt_model_l Y ny))
    (card : Ra_card_d θ N) (dt : M.mem δ θ) (sub : M.MemberSubset θ Y)
    (ja : M.MemberSubset J α) (tags : It_tag_d J O X₀ p t)
    (al : M.mem α N) (tn : M.mem T N) (jn : M.mem J N) (on : M.mem O N) (gn : M.mem G N)
    (yn : M.mem Y N) (pn : M.mem P N) (qn : M.mem Q₀ N) (ln : M.mem L N) (hn : M.mem H N)
    (ans : Itb_match_d α T J O G X₀ Y P Q₀ L H B) :
    M.mem B N ∨ Itp_length_fault_d O R ∨ Im_woodin_d Z := by
  by_cases bad : Itp_length_fault_d O R ∨ Im_woodin_d Z
  · exact .inr bad
  have diag := (tree.diagram.atomic_l Z tree.omega).tail_l k ja
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) lev
  refine .inl (ans.return_l k tr ne l solve diag al tn jn on gn tags ty yn pn qn ln hn ?_)
  intro B' other
  exact (other.high_unique_l CM tree models sel root lim lx acc tr ne l keep all common ob lev cy
    ny kp sep (tr _ yn) card dt sub (fun _ h => h) (fun _ h => h) ans).resolve_right bad

end YesMetaZFC.SetTheory.LargeCardinal
