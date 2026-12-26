import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InitialSegment

/-! # 主动谓词追加一行并保持此前整条序列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j d γ γ' P x b r A V t h H D F q p u : M.Domain}
variable {χ B L W G Y' b' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在索引层 X 上用主动谓词的两个标号追加整行。
标号 0 保留旧记录，标号 1 在下一步首次出现。 -/
theoremₛ Eg_index_d.append_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d b χ L) (acc : Ra_acceptable_d k A L)
    (cut : Ra_cut_d A X D) (seq : Eg_sequence_d k ω D) :
    ∃ F r H P W, Eg_trace_d ω d L X j F ∧ Eg_test_bound_d d L X r ∧
      Eg_active_d ω A X d r χ L F H ∧ Ra_append_d X H L P ∧ Ra_cut_d P X D ∧
      InnerModel.Ja_value_d P L X ∧ Ja_step_d P X W ∧ M.MemberSubset P W ∧
      Eg_record_d k ω P L d F X ∧ Eg_sequence_d k ω P := by
  haveₛ⟨F,⟨γ',Y',j',b',S,data,part,_,space,fam⟩,trace⟩ :=
    idx.row_l Z hw acc (B := A) fun _ _ => Iff.rfl
  haveₛ⟨_,lx,_,_,_,dc,cl,card,_⟩ := idx
  have ol := card.2.1
  have ht := ra_height_part_iff_l.mp part
  haveₛ⟨r,bound⟩ := eg_test_bound_l Z ol lx ht (ol.transitive _ cl _ dc)
  haveₛ⟨H,act⟩ := eg_active_exists_l Z ω A X d r χ L F
  haveₛ⟨P,app⟩ := ra_append_exists_l Z X H L
  have old := act.same_l Z ol lx ht app
  have lp := act.level_l Z ol lx ht app
  haveₛ⟨W,step⟩ := ja_step_exists_l K P X
  have tr := ja_value_trans_l K lx
  have out : ¬ M.mem L X := fun h => KP.mem_irrefl_d k L ((ht L).mpr ⟨h,ol⟩)
  have row : Eg_record_d k ω P L d F X :=
    ⟨A,χ,r,H,⟨γ',Y',j',b',S,data,part,(fun x h => (old x h).symm),space,fam⟩,
      bound,act,fun _ h => app.row_l tr out k h⟩
  have keep : Ra_cut_d P X D :=
    ⟨fun x h => ⟨(cut.1 _ h).1,(old _ (cut.1 _ h).1).mp (cut.1 _ h).2⟩,
      fun x hx hp => cut.2 x hx ((old _ hx).mpr hp)⟩
  have same x (h : M.mem x X) : M.mem x D ↔ M.mem x P :=
    ⟨fun q => (keep.1 _ q).2,keep.2 _ h⟩
  have ld := ja_value_trace_l K ol lx cut
  refine ⟨F,r,H,P,W,trace,bound,act,app,keep,lp,step,?_,row,?_⟩
  · intro p pp
    rcases (app p).mp pp with ⟨px,_⟩ | ⟨t,tx,tag,_⟩
    · exact (ja_step_spec_l K step).2.1 _ px
    exact (eg_appears_l Z ol lp ht tx tag step).1
  intro p pp
  rcases (app p).mp pp with ⟨px,_⟩ | ⟨t,tx,tag,_⟩
  · haveₛ⟨u,t,V,e,G,tag,tv,before⟩ := seq p (keep.2 p px pp)
    exact ⟨u,t,V,e,G,tag,tv,(before.move_l Z ol ld (tag.mem_l M tr px).1 same).2.2⟩
  exact ⟨L,t,X,d,F,tag,tx,row⟩

/-- 一个宏后继只能读到旧记录和当前层号的记录。
若更高行号 r 已在 W 中出现，则 r 属于自己的行号层，违反高度计算。 -/
theoremₛ Eg_sequence_d.at_step_l (seq : Eg_sequence_d k ω P)
    (ol : M.IsOrdinal L) (lp : InnerModel.Ja_value_d P L X) (step : Ja_step_d P X W)
    (pw : M.mem p W) (pp : M.mem p P) :
    M.mem p X ∨ ∃ t d F, KPair_d M p L t ∧ M.mem t X ∧ Eg_record_d k ω P L d F X := by
  have tr := ja_value_trans_l K lp
  haveₛ⟨r,t,V,e,G,tag,tv,earlier⟩ := seq p pp
  haveₛ⟨or',lv,hv,_⟩ := earlier.level_l Z
  rcases KP.ordinal_trichotomy_l k or' ol with rfl | rl | lr
  · obtain rfl := ja_value_unique_l K lv lp
    exact .inr ⟨t,e,G,tag,tv,earlier⟩
  · have rx := ja_value_ordinals_l K ol lp _ rl
    have tx := tr _ (ja_value_mem_l K rl lv lp) _ tv
    exact .inl ((ja_value_closed_l K ol lp).1 .opair r t r rx tx rx p (rd_opair_value_l Z.1 tag))
  have rw := (tag.mem_l M (ja_step_trans_l K tr step) pw).1
  have rv := (ja_value_equation_l K lv r).mpr ⟨L,lr,X,lp,W,step,rw⟩
  exact (KP.mem_irrefl_d k r ((hv r).mpr ⟨rv,or'⟩)).elim

/-- 反向读取整条序列的宏后继。只追加当前行给出同一个 W。 -/
theoremₛ Eg_sequence_d.append_step_l (seq : Eg_sequence_d k ω P)
    (spot : Eg_row_at_d k ω P d L F X A χ) (act : Eg_active_d ω A X d b χ L F H)
    (row : ∀ t, M.mem t X → (Rd_entry_d L t P ↔ ∃ q, M.mem q H ∧ Ra_tag_d 1 X q t))
    (app : Ra_append_d X H L D) (step : Ja_step_d P X W) : Ja_step_d D X W := by
  haveₛ⟨_,_,_,_,_,idx,part,agree,_⟩ := spot
  haveₛ⟨_,lx,_,_,_,_,_,card,_⟩ := idx
  have ol := card.2.1
  have ht := ra_height_part_iff_l.mp part
  have lp := ja_value_congr_l K ol lx (B := P) fun x h => (agree x h).symm
  have tr := ja_value_trans_l K lx
  have tw := ja_step_trans_l K tr step
  have old x (xx : M.mem x X) := (agree x xx).trans (act.same_l Z ol lx ht app x xx)
  apply ja_step_congr_l K step
  intro y yw p py
  constructor
  · intro pp
    rcases seq.at_step_l Z ol lp step (tw _ yw _ py) pp with px | ⟨t,_,_,tag,tv,_⟩
    · exact (old p px).mp pp
    exact (app p).mpr (.inr ⟨t,tv,tag,(row t tv).mp ⟨p,tag,pp⟩⟩)
  intro pd
  rcases (app p).mp pd with ⟨px,_⟩ | ⟨t,tx,tag,hit⟩
  · exact (old p px).mpr pd
  haveₛ⟨u,key,up⟩ := (row t tx).mpr hit
  exact I.unique key tag ▸ up

end YesMetaZFC.SetTheory.LargeCardinal
