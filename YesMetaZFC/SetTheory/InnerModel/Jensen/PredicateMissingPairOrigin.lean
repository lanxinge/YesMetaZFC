import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairHull
import YesMetaZFC.SetTheory.InnerModel.Recursion.RangeRigidity

/-! # 固定生成界上的来源刚性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g x y a b r V h q p v β B : M.Domain}
variable {T U W ζ K C l : M.Domain}

/-- 从末模型识别来源所需的数据。参数对在末模型内最小，
值域由末界以上的给定界 r 和末模型的这一参数包单值生成。 -/
def Rmp_origin_d (l : M.Models KP) (ω β V h r j : M.Domain)
    (sy : Spred_d (kp_pair_l l) b Y U S) (kind : Ru_kind M) : Prop :=
  ∃ p ζ q, Rmp_first_d l ω β V h p ζ ∧ M.MemberSubset ζ r ∧ KPair_d M q p h ∧
    ∀ y, M.mem y Y → ((∃ x, Rd_entry_d x y j) ↔ Rp_term_d ω r sy kind q y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sy : Spred_d I b Y U S} {kind : Ru_kind M}
include Z

/-- 同一末模型、同一次数、同一生成界决定同一来源。
先由最早性认回目标的有限参数，再由值域唯一认回传递源与整张图。 -/
theoremₛ Rmp_origin_d.rigidity_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    {sx : Spred_d I c X B R} {su : Spred_d I e W C T}
    (tx : M.TransitiveSet X) (tw : M.TransitiveSet W)
    (f : Spred_s0map_d I c R b S j sx.1 sy.1) (g : Spred_s0map_d I e T b S j' su.1 sy.1)
    (left : Rmp_origin_d k ω β V h r j sy kind)
    (right : Rmp_origin_d k ω β V h r j' sy kind) :
    X = W ∧ B = C ∧ j = j' := by
  haveₛ⟨p,ζ,q,a,_,tag,old⟩ := left
  haveₛ⟨_,_,_,d,_,key,out⟩ := right
  obtain ⟨rfl,rfl⟩ := a.unique_l Z hw ob d
  obtain rfl := I.unique tag key
  have eq y : (∃ x, Rd_entry_d x y j) ↔ ∃ x, Rd_entry_d x y j' := by
    by_cases yy : M.mem y Y
    · exact (old _ yy).trans (out _ yy).symm
    exact iff_of_false (fun ⟨_,v⟩ => yy (f.inject.1.output_mem_of_pairMember v))
      (fun ⟨_,v⟩ => yy (g.inject.1.output_mem_of_pairMember v))
  obtain ⟨rfl,rfl⟩ := Fn0_d.range_rigidity_l k tx tw (fn0_of_function_l k f.inject.1)
    (fn0_of_function_l k g.inject.1) (fun {_ _ _ _} => f.mem_l k sx sy)
    (fun {_ _ _ _} => g.mem_l k su sy) eq
  refine ⟨rfl,Z.1.eq_of_same_members B C fun x => ?_,rfl⟩
  by_cases xx : M.mem x X
  · haveₛ⟨y,_,xy⟩ := f.inject.1.2.2 x xx
    exact (f.pred_l k sx sy xy).trans (g.pred_l k su sy xy).symm
  exact iff_of_false (mt (sx.2.1 x) xx) (mt (su.2.1 x) xx)

end YesMetaZFC.SetTheory.InnerModel
