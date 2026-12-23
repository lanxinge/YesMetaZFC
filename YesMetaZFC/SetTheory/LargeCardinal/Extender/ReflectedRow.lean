import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.ReadMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedReflection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.OneSmall

/-! # 从被动层的完整反射到行的外部反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X S j d f g P x y b r δ A V n h H F q u χ μ : M.Domain}
variable {m E B J L U ξ K C : M.Domain}

/-- 真正的索引行在临界点层已有完整反射，但外部看临界点已被压小，
临界点的一元投影有一列正集交为空，整个扩张子也有无共同赋值的测试列。 -/
def Eg_counter_d (l : M.Models KP) (ω P L V d F : M.Domain) : Prop :=
  (∃ J, InnerModel.Ja_value_d P d J ∧ M.mem J V ∧ Ra_height_d d J ∧
    ∃ n, ∃ m : (rt_model_l J n).Models ZFC, Ek_complete_d (M := rt_model_l J n) ∧
      ∃ ξ, Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l m))) ξ) ∧
  (∃ u, M.mem u d ∧ M.Equinumerous (kp_pair_l l) u d) ∧
  (∃ U G, Eo_projection_d ω d L V F U ∧ Fn0_d ω U G ∧
    ¬ ∃ x, M.mem x d ∧ ∀ i A, Rd_entry_d i A G → M.mem x A) ∧
  ∃ H f, Ef_levels_d ω d H ∧ Es_fiber_d (kp_pair_l l) ω L F H f ∧ ∀ g, ¬ Ef_fiber_d ω d H g

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 将前一层的完整反射延伸到临界点像层，再沿索引图反射回临界点层。
原来那座塔的高度不必在图的值域中。 -/
theoremₛ Eg_index_d.critical_l (all : Ek_total_d ω δ C V)
    (acc : Ra_acceptable_d k P L) (idx : Eg_index_d k ω V A μ U j d b χ L)
    (same : ∀ x, M.mem x V → (M.mem x P ↔ M.mem x A)) :
    Ra_agree_d χ V U ∧ ∃ J, InnerModel.Ja_value_d P d J ∧ M.mem J V ∧ Ra_height_d d J ∧
      ∃ n, ∃ m : (rt_model_l J n).Models ZFC, Ek_complete_d (M := rt_model_l J n) ∧
        ∃ ξ, Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l m))) ξ := by
  have hw := all.tower.omega
  haveₛ⟨emb,fin,_,span⟩ := idx.recover_l Z hw
  haveₛ⟨ou,lv,lu,_,crit,dc,cl,card,small,bound,_⟩ := idx
  have lp := ja_value_congr_l K card.2.1 lv (B := P) fun _ h => (same _ h).symm
  have accept := acc.congr_l Z card.2.1 lp same
  haveₛ⟨lim,_,old,J,E,ld,de,le,jv,agree,hd,n,q,m,r⟩ :=
    span.indexed_models_l Z hw ou lu lv accept cl card small emb fin crit dc bound
  have high := all.extend_l Z lim lv (ja_value_closed_l K crit.ordinal_image le).1 agree
  have tj := ja_value_trans_l K ld
  have te := ja_value_trans_l K le
  have pass := high.reflect_l Z emb tj te de n q (ZF.modelsKP (ZFC.models_zf_l m))
    (ZF.modelsKP (ZFC.models_zf_l r))
  have sub := ja_value_trans_l K lv _ jv
  have source := ja_value_congr_l K crit.ordinal ld (B := P) fun y yj => (same y (sub _ yj)).symm
  exact ⟨old,J,source,jv,hd,n,m,pass,pass.woodin_l m⟩

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include CM

/-- 只需一条真实行。不论临界点是外部基数还是一元投影具有外部可数完备性，
都直接得到含 Woodin 的内模型。否则分别取出实际的失败见证。 -/
theoremₛ Eg_row_d.counter_l (all : Ek_total_d ω δ C V)
    (lv : InnerModel.Ja_value_d P L V) (acc : Ra_acceptable_d k P L)
    (none : ¬ Im_woodin_d Z) (row : Eg_row_d k ω P d L F) :
    Eg_counter_d k ω P L V d F := by
  haveₛ⟨X,A,χ,μ,U,j,b,S,idx,_,same,seq,fam⟩ := row
  have hw := all.tower.omega
  haveₛ⟨emb,_,sub,_⟩ := idx.recover_l Z hw
  haveₛ⟨ou,lx,lu,_,crit,dc,cl,card,_⟩ := id idx
  have ol := card.2.1
  obtain rfl := ja_value_unique_l K lv (ja_value_congr_l K ol lx (B := P) fun _ h => (same _ h).symm)
  haveₛ⟨agree,J,ld,jv,ht,n,m,pass,wood⟩ := idx.critical_l Z all acc same
  have tr := ja_value_trans_l K ld
  haveₛ⟨D,seed⟩ := ed_filter_exists_l I Z j d d
  have trace := fam.trace_l Z seq V
  have dl := ol.transitive _ cl _ dc
  have fail : ¬ Dj_cc_d ω d D := fun cc =>
    none (seed.inner_l CM hw ol lv ⟨μ,ou,lu⟩ emb crit agree cc tr ht jv n m pass)
  refine ⟨⟨J,ld,jv,ht,n,m,pass,wood⟩,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    exact none (pass.height_l CM tr n m ht ⟨crit.ordinal,fun u ud eq => no ⟨u,ud,eq⟩⟩)
  · obtain ⟨G,no⟩ := Classical.not_forall.mp fail
    obtain ⟨fg,bad⟩ := Classical.not_imp.mp no
    exact ⟨D,G,trace.projection_l Z hw ol lv emb crit dl sub seed,fg,bad⟩
  apply Classical.byContradiction
  intro no
  exact fail (seed.countable_l CM ol lv emb crit hw trace sub ol dl fun H f levels lift =>
    Classical.byContradiction fun bad => no ⟨H,f,levels,lift,fun g h => bad ⟨g,h⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal
