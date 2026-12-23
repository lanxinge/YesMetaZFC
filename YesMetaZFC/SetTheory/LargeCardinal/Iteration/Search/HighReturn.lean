import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonReflection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionRegular
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Return

/-! # 高分支的回收与遗漏的反射反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R P i x δ A t H D p α β E B B' C J L : M.Domain}
variable {Q s T G N X₀ O Q₀ : M.Domain}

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

/-- 给定一次实际部分搜索的解。若原枝不在坍塌中，另一解必使每个可见参数
通过同一载体上的反射检验。短共尾列却给出一个失败参数，所以它必在可见层之外。 -/
theoremₛ Itb_match_d.high_return_l (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (sub : M.MemberSubset J α) (tags : It_tag_d J O X₀ p t)
    (al : M.mem α N) (tn : M.mem T N) (jn : M.mem J N) (on : M.mem O N) (gn : M.mem G N)
    (yn : M.mem Y N) (pn : M.mem P N) (qn : M.mem Q₀ N) (ln : M.mem L N) (hn : M.mem H N)
    (ans : Itb_match_d α T J O G X₀ Y P Q₀ L H B) :
    M.mem B N ∨ Itp_length_fault_d O R ∨
      ∃ δ C, Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧ Itv_common_d ω T O G R δ C ∧
        Ek_tower_d ω δ C ∧ (∀ D, M.mem D Y → Ek_check_d ω δ C D) ∧
        ∃ D, ¬ M.mem D Y ∧ (∀ s, M.mem s D → Eg_tuple_d ω δ s) ∧ ¬ Ek_check_d ω δ C D := by
  have ty : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,seg⟩ := ans
    exact seg.iso.transitive
  have diag := (tree.diagram.atomic_l Z tree.omega).tail_l k sub
  by_cases unique : ∀ B', Itb_match_d α T J O G X₀ Y P Q₀ L H B' → B' = B
  · exact .inl (ans.return_l k tr ne l solve diag al tn jn on gn tags ty yn pn qn ln hn unique)
  obtain ⟨B',bad⟩ := Classical.not_forall.mp unique
  obtain ⟨other,diff⟩ := Classical.not_imp.mp bad
  rcases ans.common_reflection_l CM tree models sel root lim lx acc other (Ne.symm diff)
    with fault | ⟨δ,C,all,cf,_,common,tower,test⟩
  · exact .inr (.inl fault)
  haveₛ⟨D,words,miss⟩ := tower.short_l Z cf
  exact .inr (.inr ⟨δ,C,all,cf,common,tower,fun E ey => test _ ey ey,
    D,fun dy => miss (test _ dy dy),words,miss⟩)

end YesMetaZFC.SetTheory.LargeCardinal
