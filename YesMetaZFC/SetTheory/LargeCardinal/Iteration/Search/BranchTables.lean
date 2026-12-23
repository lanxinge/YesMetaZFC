import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.ComposeTables
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableTests
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 两个部分搜索解给出的共尾有限元反射表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f f' g P P' i x b δ A V n z h : M.Domain}
variable {H q α β μ E B B' C J L Q T W G Y' V' H' X₀ J' L' q' O : M.Domain}
variable {K X₁ m Q₀ Q₁ : M.Domain}

/-- 同一临界点在两个可见初段中的测试都回到作用段。有临界点本身时，
相应初段里也没有压小它的单射。 -/
defₛ Itv_endpoint_d (k : M.Models KP) (ω T O G R δ Y Y' d V : M.Domain) : Prop :=
  Itv_stable_d ω T O G R δ d V ∧
    (∃ K S, Ep_source_d (kp_pair_l k) ω d K V S) ∧
    Ea_subset_d ω d Y V ∧ Ea_subset_d ω d Y' V ∧
    (M.mem d Y → Ra_card_d d Y) ∧ (M.mem d Y' → Ra_card_d d Y')

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel

section
variable (ordered : Itp_length_order_d O R)
include ordered
variable (cf : M.IsCofinalOrdinalSequence I g ω δ)
    (links : ∀ ⦃n m d d'⦄, M.SuccessorOf m n → Rd_entry_d n d g → Rd_entry_d m d' g →
      Itv_link_d k ω T O G R P A d d')
include cf links

/-- 末端 μ 的基数性使用再下一条边。μ 必须在临界点列上，
只知道它低于某个作用的长度并不足够。 -/
theoremₛ Itv_station_d.endpoint_l
    (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (left : Itv_branch_d T O G B Y q f) (right : Itv_branch_d T O G B' Y' q' f')
    (nd : Rd_entry_d n d g) (sv : Itv_station_d ω T O G R d V) :
    Itv_endpoint_d k ω T O G R δ Y Y' d V := by
  have stable := sv.stable_l CM tree models sel ordered cf links nd
  have card := stable.2.2.2.1
  haveₛ⟨_,_,src⟩ := stable.source_l CM tree models
  exact ⟨stable,⟨_,_,src⟩,
    sv.visible_l CM tree models sel ordered branch left,
    sv.visible_l CM tree models sel ordered other right,
    sv.card_l CM tree models sel ordered branch left src card,
    sv.card_l CM tree models sel ordered other right src card⟩
end

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

/-- 一对不同候选枝给出行长违例，或对每个公共参数给出一个固定临界点、
共尾多的目标基数与相应的实际关系表。每张表属于其末端基数的实际作用段。 -/
theoremₛ Itb_match_d.tables_l
    (one : Itb_match_d α T J O G X₀ Y P Q₀ L H B)
    (two : Itb_match_d α T J' O G X₁ Y' P' Q₁ L' H' B') (ne : B ≠ B') :
    Itp_length_fault_d O R ∨ ∃ δ, Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧
      ∀ C, ((∀ x, ¬ M.mem x C) ∨ M.mem C Y ∧ M.mem C Y') →
        ∃ d V, M.mem d δ ∧ Itv_endpoint_d k ω T O G R δ Y Y' d V ∧
          ∀ x, M.mem x δ → ∃ μ W E, M.mem x μ ∧ M.mem μ δ ∧
            Itv_endpoint_d k ω T O G R δ Y Y' μ W ∧ M.mem E W ∧ Ek_reflect_d ω C d μ V W E := by
  rcases one.reflect_l CM tree models sel root lim lx acc two ne with bad | ⟨ordered,δ,all,cf,reflect⟩
  · exact .inl bad
  have diag := tree.diagram.atomic_l Z tree.omega
  haveₛ⟨q,f,left⟩ := one.visible_l Z diag
  haveₛ⟨q',f',right⟩ := two.visible_l Z diag
  refine .inr ⟨δ,all,cf,?_⟩
  intro C hC
  haveₛ⟨g,seq,links⟩ := reflect C hC
  haveₛ⟨z,d,V,zd,dd,sv,run⟩ := tree.compose_l CM models sel ordered seq links root lim lx acc
  refine ⟨d,V,dd,sv.endpoint_l CM tree models sel ordered seq links one.1 two.1 left right zd,?_⟩
  intro x xd
  haveₛ⟨n,μ,W,E,nm,xm,md,sw,ew,table⟩ := run x xd
  exact ⟨μ,W,E,xm,md,sw.endpoint_l CM tree models sel ordered seq links one.1 two.1 left right nm,ew,table⟩

end YesMetaZFC.SetTheory.LargeCardinal
