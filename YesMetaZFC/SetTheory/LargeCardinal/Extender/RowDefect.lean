import YesMetaZFC.SetTheory.LargeCardinal.Extender.RestrictedEdge
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage

/-! # 把跨前驱的谓词分歧限制到供体
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d x y b A V h H F E B L Q T U W N π : M.Domain}
variable {θ K C : M.Domain}

/-- 供体自身可读的相干性反例。截取供体的 d⁺ 层 V 后用 F 作超幂，
将 J_d 上的谓词截面 Q 送到 R。行长 L 以下有一点在 R 与原谓词 B 中
标记相反。数据中不涉及发生分歧时的树或前驱。 -/
def Eg_defect_d (l : M.Models KP) (ω N B d L F : M.Domain) : Prop :=
  ∃ θ V C Q W π R H x,
    M.mem d θ ∧ Ra_card_d θ N ∧ Ra_local_size_d d θ N ∧
    InnerModel.Ja_value_d B θ V ∧ Ra_height_d θ V ∧ Ra_agree_d d V N ∧
    InnerModel.Ja_value_d B d C ∧ M.mem C V ∧ M.mem Q V ∧ Ra_cut_d B C Q ∧
    Eg_edge_d l ω V W π d L F ∧ Rd_entry_d Q R π ∧ InnerModel.Ja_value_d R L H ∧
    M.mem x H ∧ ¬ (M.mem x R ↔ M.mem x B)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 作用段 X 与供体 N 到临界点为止已经相同。若后继在行长以下
与供体发生分歧，把实际作用限制到 V，得到只用供体数据的反例。 -/
theoremₛ Eg_edge_d.defect_l (hw : M.IsOmega ω)
    (step : Eg_edge_d k ω X Y j d L F)
    (ax : Ra_closed_d A X) (fin : Ra_fin_map_d k X A Y E j)
    (dt : M.mem d θ) (card : Ra_card_d θ N) (num : Ra_local_size_d d θ N)
    (lv : InnerModel.Ja_value_d B θ V) (ht : Ra_height_d θ V)
    (own : Ra_agree_d d V N) (low : Ra_agree_d d V X)
    (lc : InnerModel.Ja_value_d A d C) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (lu : InnerModel.Ja_value_d B L U) (xu : M.mem x U) (bad : ¬ (M.mem x E ↔ M.mem x B)) :
    Eg_defect_d k ω N B d L F := by
  haveₛ⟨b,crit,sub⟩ := step.critical
  have ld := ja_value_congr_l K crit.ordinal lc same
  have cv := ja_value_mem_l K dt ld lv
  haveₛ⟨Q,cut⟩ := ra_cut_exists_l k B C
  have qv := (ja_value_closed_l K card.2.1 lv).2 _ cv _ cut
  have local' : Ra_cut_d A C Q := by
    rw [ra_cut_iff_l]
    exact fun y => (ra_cut_iff_l.mp cut y).trans (and_congr_right fun h => (same y h).symm)
  haveₛ⟨T,_,ct⟩ := step.map.inject.1.2.2 C (low.sub _ cv)
  haveₛ⟨R,_,qr⟩ := step.map.inject.1.2.2 Q (low.sub _ qv)
  haveₛ⟨_,_,_,hist,_⟩ := step.map.history_l Z fin step.src.transitive ax crit.ordinal lc crit.image ct
  have target := ja_value_trace_l K crit.ordinal_image (ra_history_sound_l Z hist).1 (fin.cut ct qr local')
  haveₛ⟨H,lh⟩ := ja_value_exists_l K R L
  have tr := ja_value_mono_l K sub lh target
  have tags y (yh : M.mem y H) : M.mem y R ↔ M.mem y E := by
    exact ((ra_cut_iff_l.mp (fin.cut ct qr local')) y).trans (and_iff_right (tr _ yh))
  haveₛ⟨W,π,res,row,_⟩ := step.restrict_l Z hw card.2.1 lv low
  have miss : ∃ y, M.mem y H ∧ ¬ (M.mem y R ↔ M.mem y B) := by
    apply Classical.byContradiction
    intro no
    have eq := ja_value_congr_l K step.length lh (B := B)
      (fun y yh => Classical.byContradiction fun h => no ⟨y,yh,h⟩)
    obtain rfl := ja_value_unique_l K eq lu
    exact bad ((tags x xu).symm.trans (Classical.byContradiction fun h => no ⟨x,xu,h⟩))
  haveₛ⟨y,yh,flip⟩ := miss
  exact ⟨θ,V,C,Q,W,π,R,H,y,dt,card,num,lv,ht,own,ld,cv,qv,cut,row,(res.2 _ _).mpr ⟨qv,qr⟩,
    lh,yh,flip⟩

end YesMetaZFC.SetTheory.LargeCardinal
