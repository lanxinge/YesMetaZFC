import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.VisibleRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Admissible
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChangeTheory

/-! # 变化点理论从可读序列传递到共尾像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ P i x a b A V n h D F p α η χ m E : M.Domain}
variable {s T U W K : M.Domain}

/-- 谓词在层级内实际增加了一条没有对应索引行的记录。 -/
def Eg_unreadable_d (l : M.Models KP) (ω A α : M.Domain) : Prop :=
  ∃ i U W p, M.mem i α ∧ InnerModel.Ja_value_d A i U ∧ Ja_step_d A U W ∧
    M.mem p A ∧ M.mem p W ∧ ¬ M.mem p U ∧ ¬ Eg_recorded_d l ω A p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (acc : Ra_acceptable_d k A α)
include Z

/-- 从真正发生变化的那一步取出一行，或者直接给出损坏的条目。 -/
theoremₛ eg_changed_row_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (acc : Ra_acceptable_d k A α)
    (ia : M.mem i α) (fresh : Ra_change_d A i U) :
    Eg_unreadable_d k ω A α ∨ ∃ d F, Eg_record_d k ω A i d F U := by
  haveₛ⟨lu,W,p,step,pa,pw,pu⟩ := fresh
  by_cases read : Eg_recorded_d k ω A p
  · have good : Ra_acceptable_d k A i := fun a h => acc a (oa.transitive _ ia _ h)
    haveₛ⟨_,d,F,_,_,row,_⟩ := read.first_l Z hw (oa.mem ia) lu step good pw pu
    exact .inr ⟨d,F,row⟩
  exact .inl ⟨i,U,W,p,ia,lu,step,pa,pw,pu,read⟩

include oa in
/-- 谓词只取层内对象时，无损坏条目等价于整条序列的编码条件。 -/
theoremₛ eg_readable_iff_l (lx : InnerModel.Ja_value_d A α X) (sub : M.MemberSubset A X) :
    ¬ Eg_unreadable_d k ω A α ↔ Eg_sequence_d k ω A := by
  refine ⟨fun good p pa => ?_,fun seq ⟨_,_,_,p,_,_,_,pa,_,_,bad⟩ => bad (seq p pa)⟩
  apply Classical.byContradiction
  intro bad
  haveₛ⟨i,ia,U,lu,W,step,pw⟩ := (ja_value_equation_l K lx p).mp (sub p pa)
  obtainₛ T,cut := ⟪j ∈ α | ∃ V Y, InnerModel.ja_value_sat_l(A,j,V) ∧
    InnerModel.ja_step_sat_l(A,V,Y) ∧ p ∈ Y⟫
  haveₛ⟨j,jt,min⟩ := KP.mem_minimal_exists_d k (set := T) ⟨i,(cut _).mpr ⟨ia,U,W,lu,step,pw⟩⟩
  haveₛ⟨ja,V,Y,lv,next,py⟩ := (cut _).mp jt
  refine good ⟨j,V,Y,p,ja,lv,next,pa,py,?_,bad⟩
  intro pv
  haveₛ⟨b,bj,D,ld,E,s,pe⟩ := (ja_value_equation_l K lv p).mp pv
  exact min b ((cut _).mpr ⟨oa.transitive _ ja _ bj,D,E,ld,s,pe⟩) bj

variable (fin : Ra_fin_map_d k X A Y P j) (co : Ra_cofinal_d Y j)
    (lx : InnerModel.Ja_value_d A α X)
    (lim : M.IsLimitOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (eg : M.mem η γ) (fresh : Ra_change_d P η V)
include hw oa acc fin co lx lim ly eg fresh

/-- 可读序列的共尾像中，每个变化点仍有统一编号界，前一层满足去幂集的 ZFC。
这一结论没有要求像中的扩张子图事先存在。 -/
theoremₛ eg_change_model_l (nv : Nonempty {x // M.mem x V}) :
    Eg_unreadable_d k ω A α ∨
      (∃ χ, M.mem χ η ∧ Ra_local_size_d χ η V) ∧ (rt_model_l V nv).Models ZFCMinus := by
  by_cases bad : Eg_unreadable_d k ω A α
  · exact .inl bad
  have localModel {i U} (ia : M.mem i α) (mark : Ra_change_d A i U) :
      (∃ χ, M.mem χ i ∧ Ra_local_size_d χ i U) ∧ ∃ n, (rt_model_l U n).Models ZFCMinus := by
    haveₛ⟨d,F,row⟩ := (eg_changed_row_l Z hw oa acc ia mark).resolve_left bad
    exact row.model_l Z hw fun a h => acc a (oa.transitive _ ia _ h)
  right
  constructor
  · rcases fin.change_size_l Z co oa lx lim ly eg fresh with small | ⟨i,U,ia,mark,no⟩
    · exact small
    exact (no (localModel ia mark).1).elim
  rcases fin.change_models_l Z co oa lx lim ly eg fresh nv ZFCMinus with m | ⟨i,U,ia,mark,no⟩
  · exact m
  haveₛ⟨n,m⟩ := (localModel ia mark).2
  exact (no n m).elim

end YesMetaZFC.SetTheory.LargeCardinal
