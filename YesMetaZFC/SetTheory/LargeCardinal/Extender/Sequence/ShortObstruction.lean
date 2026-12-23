import YesMetaZFC.SetTheory.LargeCardinal.Extender.CardinalFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCompletion
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.IndexHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.IndexOmission
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestLevel

/-! # 真截点的两种补全位置同时失败
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d d' γ f g P i x b r A V z t h H v w : M.Domain}
variable {α χ μ E B L T U W G K l : M.Domain}

/-- 指定索引 α 的两种放置都被排除。原谓词在 α 处无此临界点的记录，
而任何较早行的索引超幂都达不到 α。 -/
def Eg_unplaced_d (l : M.Models KP) (ω P d α : M.Domain) : Prop :=
  (∀ G W, ¬ Eg_record_d l ω P α d G W) ∧
  ∀ v, M.mem v α → ∀ e G W V g, Eg_record_d l ω P v e G W →
    Eg_edge_d l ω W V g e v G → ¬ M.mem α V

/-- 对基数 r 以下的真截点 w，保留实际短商、共同后继 α 和未出现的补全表。 -/
def Eg_short_gap_d (l : M.Models KP) (ω P X Y j d b r w : M.Domain) : Prop :=
  ∃ U i f α H E T,
    Eg_cut_d l ω X Y j d w U i f ∧ (∀ t, M.mem t r → Rd_entry_d t t f) ∧
    M.mem w α ∧ M.MemberSubset α r ∧ Ra_card_d α U ∧ Ra_local_size_d w α U ∧
    Ra_card_d α X ∧ Ra_local_size_d w α X ∧ InnerModel.Ja_value_d P b H ∧ Ra_agree_d d H X ∧
    Eg_edge_d l ω X U i d α E ∧ Eg_bound_d ω X i d α w ∧
    Eg_piece_d ω α E H T ∧ ¬ M.mem E X ∧ ¬ M.mem T X ∧ Eg_unplaced_d l ω P d α

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若 w 已界住 r 以下全部生成元且 b ≤ w < r，则 w 的短商给出
一个具体的初段障碍。两种放置均在同一 α 上排除，不必在第二个超幂内解码新行。 -/
theoremₛ Eg_index_d.obstruction_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d d' χ L)
    (pred : ∀ x, M.mem x X → (M.mem x P ↔ M.mem x A)) (acc : Ra_acceptable_d k P L)
    (test : Eg_test_bound_d d L X b) (card : Ra_card_d r X)
    (bw : M.MemberSubset b w) (wr : M.mem w r) (bound : Eg_bound_d ω X j d r w) :
    Eg_short_gap_d k ω P X Y j d b r w := by
  haveₛ⟨map,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,la,_,_,crit,_,_,top,_⟩ := id idx
  have ol := top.2.1
  have lx := ja_value_congr_l K ol la (B := P) (fun x h => (pred x h).symm)
  have acc' := acc.congr_l Z ol lx pred
  have dw := bw _ test.1
  have dr := card.2.1.transitive _ wr _ dw
  haveₛ⟨ht,U,i,f,α,t,cut,point,rt,fix,_,wa,ar,next,local',ac,size⟩ :=
    idx.short_successor_l Z hw acc' dr card wr bound
  have lim := ht.nonempty_limit_l Z ol lx card.1
  haveₛ⟨lb,H,lh,_,same⟩ := test.layer_l Z hw (crit.limit_l Z map) lim lx ht acc
  have oa := ac.2.1
  have ba := KP.ordinal_mem_transitive_of_subset_l k lb.1 (oa.mem wa) bw oa.transitive wa
  haveₛ⟨E,_,_,_,edge,high⟩ := cut.completion_l Z hw ol lx point
    (fun x xw => fix x (card.2.1.transitive _ wr _ xw)) (oa.mem wa) oa
    (oa.transitive _ wa _ dw) (oa.transitive _ wa) (fun x xa => rt _ (ar _ xa))
  haveₛ⟨out,T,piece,miss⟩ := edge.index_out_l Z hw ol lx acc wa ac size lh ba same wa high
  refine ⟨U,i,f,α,H,E,T,cut,fix,wa,ar,next,local',ac,size,lh,same,edge,high,piece,out,miss,?_,?_⟩
  · intro G W row
    have al := (ht α).mpr ⟨ac.1,oa⟩
    haveₛ⟨μ,ma,code⟩ := row.index_number_l Z hw ol lx (fun z h => acc z (ol.transitive _ al _ h))
      ac.1 lh same ba
    exact ac.2.2 _ ma code
  intro v va e G W V g row step
  exact (row.index_height_l Z hw ol lx acc step va wa ac size).2

end YesMetaZFC.SetTheory.LargeCardinal
