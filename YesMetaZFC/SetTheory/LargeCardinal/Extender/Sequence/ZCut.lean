import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ShortObstruction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorClosure

/-! # 相同后继索引的 Z 型回退
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d f P i b r z t u v w α U K l : M.Domain}

/-- 截到 v 的实际短商将 α 算作 v 的后继基数。 -/
def Eg_cut_index_d (l : M.Models KP) (ω X Y j d v α : M.Domain) : Prop :=
  ∃ U i f, Eg_cut_d l ω X Y j d v U i f ∧
    M.mem v α ∧ Ra_card_d α U ∧ Ra_local_size_d v α U

/-- 在已算出索引 α 的自然截点 w 上检验 Z 型。
只有紧跟极限自然截点 v 且两商算出同一索引时，才向下退一位。 -/
def Eg_z_d (l : M.Models KP) (ω X Y j d b w α : M.Domain) : Prop :=
  ∃ v, M.SuccessorOf w v ∧ M.IsLimitOrdinal v ∧ Eg_natural_d ω X j d b v v ∧
    Eg_cut_index_d l ω X Y j d v α

/-- 两个可选位置都不存在的非 Z 型自然截点。 -/
def Eg_missing_cut_d (l : M.Models KP) (ω P X Y j d b v α : M.Domain) : Prop :=
  Eg_natural_d ω X j d b v v ∧ Eg_cut_index_d l ω X Y j d v α ∧
    ¬ Eg_z_d l ω X Y j d b v α ∧ Eg_unplaced_d l ω P d α

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_z_d.not_limit_l (lim : M.IsLimitOrdinal v) :
    ¬ Eg_z_d k ω X Y j d b v α := by
  rintro ⟨u,succ,_⟩
  haveₛ⟨t,tv,ut⟩ := lim.2.2 u succ.predecessor_mem
  rcases (succ t).mp tv with tu | eq
  · exact KP.mem_irrefl_d k _ ((lim.1.mem tv).transitive _ ut _ tu)
  exact KP.mem_irrefl_d k _ (Z.1.eq_of_same_members _ _ eq ▸ ut)

/-- 同一索引的缺位只用一次。Z 型时退回紧邻的极限截点，
该处必为非 Z 型，无需再求一份补全表。 -/
theoremₛ Eg_short_gap_d.non_z_l (ord : M.IsOrdinal r) (wr : M.mem w r)
    (natural : Eg_natural_d ω X j d b w w) (gap : Eg_short_gap_d k ω P X Y j d b r w) :
    ∃ v α, M.mem v r ∧ (v = w ∨ M.SuccessorOf w v) ∧ M.MemberSubset α r ∧
      Ra_card_d α X ∧ Eg_missing_cut_d k ω P X Y j d b v α := by
  haveₛ⟨U,i,f,α,_,_,_,cut,_,wa,ar,ac,size,old,_,_,_,_,_,_,_,_,out⟩ := gap
  by_cases z : Eg_z_d k ω X Y j d b w α
  · haveₛ⟨v,next,lim,nat,idx⟩ := z
    exact ⟨v,α,ord.transitive _ wr _ next.predecessor_mem,.inr next,ar,old,nat,idx,
      Eg_z_d.not_limit_l Z lim,out⟩
  exact ⟨w,α,wr,.inl rfl,ar,old,natural,⟨U,i,f,cut,wa,ac,size⟩,z,out⟩

end YesMetaZFC.SetTheory.LargeCardinal
