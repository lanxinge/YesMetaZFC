import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyOperation
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyBase
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyHistory

/-! # 不要求不可达支撑的同序复制 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R j d i x a b r A t h H F p u : M.Domain}
variable {α β L s T U G N π O C τ v q y l δ ξ κ : M.Domain}
variable {F' G' K' O' R' T' d' κ' : M.Domain}

/-- 同一树序上逐站复制的实际条件。支撑图只需逐点受界，临界点允许缩小。
此处没有工作秩段或不可达性要求。 -/
structure Ilc_parallel_d (l : M.Models KP) (ω α T O G R T' O' G' R' L : M.Domain) : Prop where
  order : ∀ r s, Rd_entry_d r s T ↔ Rd_entry_d r s T'
  raw : Ilc_raw_d l α O G α O' G' L
  index : ∀ ⦃r s j⦄, Ilc_link_d L r s j → r = s
  unique : ∀ ⦃r j h⦄, Ilc_link_d L r r j → Ilc_link_d L r r h → j = h
  vertical : Ilc_columns_d l α O O' L
    (fun _ X _ Y j => Ra_delta_map_d l X Y j ∧ Ra_cards_d X Y j)
  step : ∀ ⦃t r ξ d κ F π τ⦄, Itp_use_d T R t r ξ d κ F →
    Ilc_link_d L r r π → Ilc_link_d L t t τ →
    ∃ δ κ' F', Itp_use_d T' R' t r ξ δ κ' F' ∧
      (∀ v, Rd_entry_d d v π → ¬ M.mem v δ) ∧
      ∀ x y, M.mem x κ → Rd_entry_d x y τ → M.mem y κ'

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 历史中的每张站图在工作模型的整个载体上保持基数。 -/
theoremₛ Ic_history_d.vertical_l (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (hist : Ic_history_d Z ω T O G R K' α H T' O' G') (hw : M.IsOmega ω)
    (row : Ic_at_d H i X A j e U β) : Ra_delta_map_d k X U j ∧ Ra_cards_d X U j := by
  haveₛ⟨_,ic,_,_,_,_,_,_,_,code,ma,_,_,model,au,rank,lim,map⟩ := hist.row_l Z row
  haveₛ⟨_,_,mx,tx⟩ := models _ _ ic
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I code mx.1
  exact Smap_d.rank_cards_l Z hw tx model.source.transitive mx ma map au rank lim

variable (src : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (levels : ∀ i κ, Rd_entry_d i κ K' ↔ ∃ p d F, Rd_entry_d i p R ∧ It_payload_d p d κ F)
    (hist : Ic_history_d Z ω T O G R K' α H T' O' G')
include Z src models levels hist

/-- 在普通树上，可从旧式复制历史导出逐站比较。此构造只用于确有该类历史的树。 -/
theoremₛ Ic_history_d.parallel_l (moved : ∀ ξ p, Ic_move_d H R ξ p → Rd_entry_d ξ p R') :
    ∃ L, Ilc_parallel_d k ω α T O G R T' O' G' R' L ∧
      ∀ r s j, Ilc_link_d L r s j ↔ r = s ∧ ∃ X A e Y β, Ic_at_d H r X A j e Y β := by
  haveₛ⟨L,raw,read⟩ := hist.raw_l Z src.diagram (show M.MemberSubset α α from fun _ h => h) src.omega
  have order r s : Rd_entry_d r s T ↔ Rd_entry_d r s T' := by
    rw [hist.order]
    exact ⟨fun h => ⟨h,(src.diagram.order.bound r s h).2⟩,And.left⟩
  refine ⟨L,⟨order,raw,fun {_ _ _} link => ((read _ _ _).mp link).1,?_,?_,?_⟩,read⟩
  · intro r j h a b
    haveₛ⟨_,_,_,_,_,_,x⟩ := (read _ _ _).mp a
    haveₛ⟨_,_,_,_,_,_,y⟩ := (read _ _ _).mp b
    exact (x.unique_l k hist.function y).2.2.1
  · intro i t j d X R u N C _ link ic mx tu mu
    haveₛ⟨eq,_,_,_,_,_,at'⟩ := (read _ _ _).mp link
    subst t
    haveₛ⟨_,ic',tu',_,_,_,_,_,_,code,_,large,_⟩ := hist.row_l Z at'
    obtain rfl := src.diagram.model_function.2 _ _ _ ic ic'
    obtain rfl := hist.diagram.model_function.2 _ _ _ tu tu'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx code
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mu large.1
    exact hist.vertical_l Z models src.omega at'
  intro t r ξ d κ F π τ use a b
  haveₛ⟨_,_,_,_,_,_,first⟩ := (read _ _ _).mp a
  haveₛ⟨_,_,_,_,_,_,last⟩ := (read _ _ _).mp b
  haveₛ⟨q,d',κ',F',move,pay,dd,kk⟩ := hist.replay_l Z src models levels first last use
  haveₛ⟨su,pred,_⟩ := use
  refine ⟨d',κ',F',⟨su,⟨pred.1,fun i => (order i t).symm.trans
    ((pred.2 i).trans (or_congr Iff.rfl (order i r)))⟩,q,moved _ _ move,pay⟩,?_,?_⟩
  · intro v dv
    obtain rfl := (hist.vertical_l Z models src.omega first).1.inject.1.1.2 _ _ _ dd dv
    exact KP.mem_irrefl_d k _
  intro x y xk xy
  have map := (hist.vertical_l Z models src.omega last).1
  transferₛ from xk via map.delta using [xy,kk] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.LargeCardinal
