import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTower
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonTables
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchTables
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTest

/-! # 从两条枝的公共参数到同一个载体上的反射检验
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P P' i x r δ A V z t h H D p α : M.Domain}
variable {β μ E B B' C J L Q T W G Y' H' X₀ J' L' O K X₁ Q₀ Q₁ : M.Domain}

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include cof common

theoremₛ Itv_common_d.tower_l (ld : M.IsLimitOrdinal δ) : Ek_tower_d ω δ C := by
  refine ⟨tree.omega,ld,common.transitive_l,common.height_l CM tree models root lim lx acc ld.1 cof,?_⟩
  intro x xc
  haveₛ⟨d,V,sv,small⟩ := (common _).mp xc
  haveₛ⟨θ,H,level,_,_,eq⟩ := sv.successor_l CM tree models root lim lx acc ld.1 cof common
  exact ⟨d,θ,H,level,(eq _).mpr small⟩

/-- 从已得到的标记中读回实际的序数截面。 -/
theoremₛ Itv_stable_d.cut_l (sv : Itv_stable_d ω T O G R δ d V)
    (mark : Ek_mark_d ω d A H) (hv : M.mem H V) :
    ∃ p, M.mem p C ∧ Ra_cut_d A d p := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨p,cap⟩ := ra_cut_exists_l k A d
  have pv := mark.cut_l Z src hv cap
  haveₛ⟨W,J,K,S,cut⟩ := sv.window_l CM tree models root lim lx acc cof common
  have pd : M.MemberSubset p d := fun x xp => (cap.1 _ xp).1
  have pw := cut.same.subset_l.set_l Z src cut.source pv pd
  exact ⟨p,cut.small _ pw (fun _ h => cut.transitive _ cut.index _ (pd _ h)),cap⟩

include ord in
theoremₛ Itv_stable_d.check_l (sv : Itv_stable_d ω T O G R δ d V)
    (run : ∀ x, M.mem x δ → ∃ μ W E, M.mem x μ ∧ M.mem μ δ ∧
      Itv_endpoint_d k ω T O G R δ Y Y' μ W ∧ M.mem E W ∧ Ek_reflect_d ω A d μ V W E) :
    Ek_check_d ω δ C A := by
  have cut {μ W E} (r : Ek_reflect_d ω A d μ V W E) :
      ∃ H D, M.mem H V ∧ M.mem D W ∧ Ek_mark_d ω d A H ∧ Ek_mark_d ω μ A D := by
    haveₛ⟨_,_,t,_,_,_,_,_,_,_,⟨H,D,hd,one,two⟩,_⟩ := r
    have read := t.read_l hd
    exact ⟨H,D,read.1.1,read.2.1,one,two⟩
  haveₛ⟨_,_,_,_,_,_,_,first⟩ := run d sv.1
  haveₛ⟨_,_,hv,_,mark,_⟩ := cut first
  refine ⟨d,sv.1,sv.2.2.1,sv.card_l CM tree models root lim lx acc ord cof common,
    sv.cut_l CM tree models root lim lx acc cof common mark hv,?_⟩
  intro x xd
  haveₛ⟨μ,W,E,xm,md,last,ew,r⟩ := run x xd
  have sw := last.1
  haveₛ⟨_,_,_,hw,_,mark'⟩ := cut r
  exact ⟨μ,md,xm,sw.card_l CM tree models root lim lx acc ord cof common,
    sw.cut_l CM tree models root lim lx acc cof common mark' hw,
    E,r.common_l CM tree models root lim lx acc ord cof common sv sw ew⟩
end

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

/-- 两个不同的候选枝要么给出行长违例，要么确定同一个传递载体。
每个公共参数各有一个固定临界点，所有高度的表都在这个载体内。 -/
theoremₛ Itb_match_d.common_reflection_l
    (one : Itb_match_d α T J O G X₀ Y P Q₀ L H B)
    (two : Itb_match_d α T J' O G X₁ Y' P' Q₁ L' H' B') (ne : B ≠ B') :
    Itp_length_fault_d O R ∨ ∃ δ C, Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧
      Itv_unbounded_d ω T O G R δ ∧ Itv_common_d ω T O G R δ C ∧
      Ek_tower_d ω δ C ∧
      ∀ D, M.mem D Y → M.mem D Y' → Ek_check_d ω δ C D := by
  rcases one.tables_l CM tree models sel root lim lx acc two ne with bad | ⟨δ,total,cf,build⟩
  · exact .inl bad
  haveₛ⟨_,seq⟩ := cf.2.1
  have ord := seq.1.1
  haveₛ⟨z,empty,_⟩ := tree.omega.1.1
  haveₛ⟨_,_,_,_,run⟩ := build z (.inl empty)
  have cofinal : Itv_unbounded_d ω T O G R δ := by
    intro x xd
    haveₛ⟨μ,W,_,xm,_,last,_⟩ := run x xd
    exact ⟨μ,W,xm,last.1⟩
  haveₛ⟨C,common⟩ := itv_common_l Z ω T O G R δ
  refine .inr ⟨δ,C,total,cf,cofinal,common,
    common.tower_l CM tree models root lim lx acc cofinal seq.1,?_⟩
  intro D dy dy'
  haveₛ⟨d,V,_,first,reach⟩ := build D (.inr ⟨dy,dy'⟩)
  exact first.1.check_l CM tree models root lim lx acc ord cofinal common reach

end YesMetaZFC.SetTheory.LargeCardinal
