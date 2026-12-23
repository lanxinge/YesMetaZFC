import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstCritical

/-! # 首个新元素所在的末端行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ P x b δ A V h D F η χ μ B U W N b' : M.Domain}
variable {K C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include CM

/-- 若首个新元素在末端本身也能解出索引行，任意该行的索引表示
都给出相同类型的反例，同时共同载体的高度严格小于行号。 -/
theoremₛ Itv_first_d.counter_l (tower : Ek_tower_d ω δ C)
    (lc : InnerModel.Ja_value_d P δ C) (pass : ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x)
    (first : Itv_first_d P γ Y δ C D N b η V W x)
    (tr : M.TransitiveSet N) (acc : Ra_acceptable_d k P η)
    (none : ¬ Im_woodin_d Z) (row : Eg_row_d k ω P d η F) :
    M.mem δ η ∧ Eg_counter_d k ω P η V d F := by
  haveₛ⟨X,A,χ,μ,U,j,b',_,idx,_,same,_⟩ := id row
  haveₛ⟨emb,fin,_,span⟩ := idx.recover_l Z tower.omega
  haveₛ⟨ou,lx,lu,_,crit,dc,ce,card,small,bound,_⟩ := idx
  have oe := card.2.1
  obtain rfl := ja_value_unique_l K first.level
    (ja_value_congr_l K oe lx (B := P) fun _ h => (same _ h).symm)
  have accept := acc.congr_l Z oe first.level same
  haveₛ⟨_,_,_,low,_⟩ := span.indexed_floor_l Z tower.omega ou lu lx accept ce card
    small emb fin crit dc bound
  haveₛ⟨lt,total⟩ := first.total_l Z tr tower lc pass oe ce low
  exact ⟨lt,row.counter_l CM total first.level acc none⟩

end YesMetaZFC.SetTheory.LargeCardinal
