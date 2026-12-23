import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.OpenPosition
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.NaturalCardinal

/-! # 被动记录的基数截面与初段条件反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ f P i x b r A t H F v w α χ μ L : M.Domain}
variable {T U N K l : M.Domain}

/-- 从同一条被动行取出完整索引图和一个不能放置的截点 v ≤ r。
保留测度图和导出图的联系，以便在完整序列上检查这个反例。 -/
def Eg_slice_failure_d (l : M.Models KP) (ω P L d F X b H r : M.Domain) : Prop :=
  ∃ A γ Y j t χ S v α, Eg_index_d l ω X A γ Y j d t χ L ∧
    (∀ x, M.mem x X → (M.mem x P ↔ M.mem x A)) ∧
    Fseq_space_d (kp_pair_l l) ω L S ∧ Es_family_d (kp_pair_l l) j d L S F ∧
    (M.mem v r ∨ v = r) ∧ Eg_failed_cut_d l ω P X Y j d b H F v α

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 直接从实际记录计算基数截面。若不成功，在 r 或更早处定位
一个非 Z 型初段条件的反例。严格低于自然长度时，这些位置都是严格初段。 -/
theoremₛ Eg_record_d.cardinal_slice_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L d F X) (acc : Ra_acceptable_d k P L)
    (test : Eg_test_bound_d d L X b) (lh : InnerModel.Ja_value_d P b H)
    (dr : M.mem d r) (card : Ra_card_d r X) :
    Eg_cardinal_slice_d ω P L F X H r ∨ Eg_slice_failure_d k ω P L d F X b H r := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨A,χ,_,_,⟨γ,Y,j,t,S,idx,_,pred,seq,fam⟩,_⟩ := id row
  haveₛ⟨U,i,f,w,cut,_,nat,_,cases'⟩ := idx.natural_cardinal_l Z hw pred ht acc test dr card
  rcases cases' with eq | ⟨_,_,v,α,vr,_,_,_,lost⟩
  · subst w
    haveₛ⟨α,index⟩ := idx.cardinal_index_l Z hw ht dr card cut
    haveₛ⟨map,_⟩ := idx.recover_l Z hw
    haveₛ⟨_,_,_,_,crit,_⟩ := id idx
    have wr := card.2.1.transitive _ dr _ (crit.above_omega_l Z hw map)
    have rl := (ht r).mpr ⟨card.1,card.2.1⟩
    have hx := test.nested_l Z ol lh dr card ol rl lx
    haveₛ lr := card.limit_l via []
    rcases row.position_l Z hw acc rl lr hx nat index with ⟨T,tx,piece⟩ | bad
    · have lim := ht.nonempty_limit_l Z ol lx hx
      haveₛ⟨μ,N,next,lm,ln,hn,low,inside,tn⟩ :=
        piece.successor_l Z hw wr lim lx ht acc test lh dr card tx
      exact .inl ⟨μ,N,T,next,lm,ln,hn,low,inside,tn,piece⟩
    exact .inr ⟨A,γ,Y,j,t,χ,S,r,α,idx,pred,seq,fam,.inr rfl,bad⟩
  exact .inr ⟨A,γ,Y,j,t,χ,S,v,α,idx,pred,seq,fam,.inl vr,lost.failed_l Z⟩

end YesMetaZFC.SetTheory.LargeCardinal
