import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Records
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion

/-! # 被动序列在初段上的保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ P x a b A t h H F p u χ L Q K : M.Domain}

theoremₛ Eg_sequence_d.empty_l (l : M.Models KP) (empty : ∀ p, ¬ M.mem p P) :
    Eg_sequence_d l ω P := fun p h => (empty p h).elim

theoremₛ Eg_record_d.congr_l (l : M.Models KP) (row : Eg_record_d l ω P L d F X)
    (old : ∀ x, M.mem x X → (M.mem x P ↔ M.mem x Q))
    (new : ∀ t, M.mem t X → (Rd_entry_d L t P ↔ Rd_entry_d L t Q)) :
    Eg_record_d l ω Q L d F X := by
  haveₛ⟨A,χ,b,H,⟨γ,Y,j,u,S,idx,ht,same,seq,fam⟩,bound,act,read⟩ := row
  exact ⟨A,χ,b,H,⟨γ,Y,j,u,S,idx,ht,(fun x h => (old x h).symm.trans (same x h)),seq,fam⟩,
    bound,act,fun t h => (new t h).symm.trans (read t h)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在较高的层 Y 内一旦看见一条记录，就能同时看见它的行号和
整份行长层。因此在 Y 上相同的谓词可互换这一行的全部记录。 -/
theoremₛ Eg_record_d.move_l (row : Eg_record_d k ω P L d F X)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (inside : M.mem L Y) (same : ∀ x, M.mem x Y → (M.mem x P ↔ M.mem x Q)) :
    M.mem L γ ∧ M.mem X Y ∧ Eg_record_d k ω Q L d F X := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨lg,xy⟩ := ht.inside_l Z ol lx ol og ly inside
  have sub := ja_value_trans_l K ly _ xy
  refine ⟨lg,xy,row.congr_l k (fun x h => same x (sub _ h)) ?_⟩
  intro t tx
  have ty := sub t tx
  exact exists_congr fun p => and_congr_right fun tag =>
    same p ((ja_value_closed_l K og ly).1 .opair L t L inside ty inside p (rd_opair_value_l Z.1 tag))

/-- 在任意层截取序列，无需预设该层的下标等于序数高度。 -/
theoremₛ Eg_sequence_d.cut_l (seq : Eg_sequence_d k ω P)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y) (cut : Ra_cut_d P Y Q) :
    Eg_sequence_d k ω Q := by
  intro p pq
  haveₛ⟨py,pp⟩ := cut.1 p pq
  haveₛ⟨L,t,X,d,F,tag,tx,row⟩ := seq p pp
  have same x (h : M.mem x Y) : M.mem x P ↔ M.mem x Q :=
    ⟨cut.2 _ h,fun a => (cut.1 _ a).2⟩
  exact ⟨L,t,X,d,F,tag,tx,(row.move_l Z og ly (tag.mem_l M (ja_value_trans_l K ly) py).1 same).2.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
