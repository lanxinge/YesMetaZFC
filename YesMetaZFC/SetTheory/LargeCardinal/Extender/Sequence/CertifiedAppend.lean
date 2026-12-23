import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Certified
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Append

/-! # 用实际单种子测度追加并保持序列证据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R j d γ P i x b r A V t h H D F p χ L : M.Domain}
variable {Q U W G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 相容阶段取并，所有旧条目的证据随同原测度图保持。 -/
theoremₛ eg_certified_union_l (R : M.Domain)
    (stages : ∀ D, M.mem D R → Eg_certified_d k ω D ∧ ∃ γ Y, M.IsOrdinal γ ∧
      InnerModel.Ja_value_d D γ Y ∧ M.MemberSubset D Y ∧
        ∀ Q, M.mem Q R → ∀ x, M.mem x Y → M.mem x Q → M.mem x D) :
    ∃ P, (∀ p, M.mem p P ↔ ∃ D, M.mem D R ∧ M.mem p D) ∧ Eg_certified_d k ω P := by
  letₛ P := ⟪⋃R⟫
  refine ⟨P,hP,fun p pp => ?_⟩
  haveₛ⟨D,dr,pd⟩ := (hP p).mp pp
  haveₛ⟨seq,γ,Y,og,ly,sub,endExt⟩ := stages _ dr
  haveₛ⟨L,t,X,d,F,tag,tx,row,ok⟩ := seq p pd
  have same x (xy : M.mem x Y) : M.mem x D ↔ M.mem x P := by
    refine ⟨fun xd => (hP x).mpr ⟨D,dr,xd⟩,fun xp => ?_⟩
    haveₛ⟨Q,qr,xq⟩ := (hP _).mp xp
    exact endExt Q qr _ xy xq
  have inside := (tag.mem_l M (ja_value_trans_l K ly) (sub p pd)).1
  exact ⟨L,t,X,d,F,tag,tx,(row.move_l Z og ly inside same).2.2,ok⟩

/-- 只给索引图上临界点处的测度作一次外部检验，或直接保留它的背景基数性。
不需要对这次追加后的每一行重新验证。 -/
theoremₛ Eg_index_d.certified_append_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d b χ L) (acc : Ra_acceptable_d k A L)
    (cut : Ra_cut_d A X D) (seq : Eg_certified_d k ω D)
    (proof : M.IsCardinal I d ∨ ∃ U, Ed_filter_d I j d d U ∧ Dj_cc_d ω d U) :
    ∃ F r H P W, Eg_trace_d ω d L X j F ∧ Eg_test_bound_d d L X r ∧
      Eg_active_d ω A X d r χ L F H ∧ Ra_append_d X H L P ∧ Ra_cut_d P X D ∧
      InnerModel.Ja_value_d P L X ∧ Ja_step_d P X W ∧ M.MemberSubset P W ∧
      Eg_record_d k ω P L d F X ∧ Eg_certified_d k ω P := by
  haveₛ⟨F,r,H,P,W,trace,bound,act,app,keep,lp,step,sub,row,_⟩ :=
    idx.append_l Z hw acc cut (seq.sequence_l k)
  haveₛ⟨map,_,le,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,lx,_,_,crit,dc,cl,card,_⟩ := idx
  have ol := card.2.1
  have ok : Eg_checked_d k ω d L X F := by
    rcases proof with big | ⟨U,seed,cc⟩
    · exact .inl big
    exact .inr ⟨U,trace.projection_l Z hw ol lx map crit (ol.transitive _ cl _ dc) le seed,cc⟩
  refine ⟨F,r,H,P,W,trace,bound,act,app,keep,lp,step,sub,row,fun p pp => ?_⟩
  rcases (app p).mp pp with ⟨px,_⟩ | ⟨t,tx,tag,_⟩
  · haveₛ⟨i,t,V,e,G,tag,tv,old,check⟩ := seq p (keep.2 _ px pp)
    have inside := (tag.mem_l M (ja_value_trans_l K lx) px).1
    have same x (xx : M.mem x X) : M.mem x D ↔ M.mem x P :=
      ⟨fun h => (keep.1 _ h).2,keep.2 _ xx⟩
    have ld := ja_value_trace_l K ol lx cut
    exact ⟨i,t,V,e,G,tag,tv,(old.move_l Z ol ld inside same).2.2,check⟩
  exact ⟨L,t,X,d,F,tag,tx,row,ok⟩

end YesMetaZFC.SetTheory.LargeCardinal
