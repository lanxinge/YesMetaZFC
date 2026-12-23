import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Records

/-! # 被动记录所标识的后继模型
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ P b r A n h F χ B L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 被动记录给出一个内部后继层。将生成元上界扩大到行号以下
的极限序数，便能直接使用后继层的分离、收集和选择公理。 -/
theoremₛ Eg_record_d.model_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (row : Eg_record_d k ω P L d F X) :
    (∃ χ, M.mem χ L ∧ Ra_local_size_d χ L X) ∧
      ∃ n, (rt_model_l X n).Models ZFCMinus := by
  haveₛ⟨A,χ,_,_,⟨γ,Y,j,b,_,idx,_,same,_⟩,_⟩ := row
  haveₛ⟨map,fin,_,span⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cl,card,num,bound,_⟩ := idx
  have ol := card.2.1
  have acc' := acc.congr_l Z ol (ja_value_congr_l K ol lx (B := P) fun _ h => (same _ h).symm) same
  haveₛ⟨lim,_,_,low,_⟩ := span.indexed_floor_l Z hw og ly lx acc' cl card num map fin crit dc bound
  have src := ja_generated_source_l Z hw ol lx crit.source
  have ay := map.acceptable_l Z fin (span.cofinal_l Z hw src map crit.image) lim lx og ly acc'
  have wl := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z map)) ol.transitive (ol.transitive _ cl _ dc)
  haveₛ⟨r,_,rl,lr,wide⟩ := card.limit_bound_l Z hw wl og ly cl num
  haveₛ⟨U,lu,_,_,model,_⟩ := card.successor_model_l Z hw lr og ly rl wide ay
  obtain rfl := ja_value_unique_l K lx lu
  exact ⟨⟨χ,cl,low⟩,model⟩

end YesMetaZFC.SetTheory.LargeCardinal
