import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAppendReading

/-! # 从原活动行到被动宏后继

旧谓词用标号 0 读取，标号 1 的记录接在行号 β 上。
由于 β 是旧层的实际高度，这一步不改动任何旧层值。
下一层在旧载体上给出的子集恰为原活动结构的内部可定义子集。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W ξ : M.Domain}
theoremₛ Eg_active_d.tags_l (act : Eg_active_d ω A X d b χ β F H) :
    ∀ p, M.mem p H → ∃ t, M.mem t X ∧ (Ra_tag_d 0 X p t ∨ Ra_tag_d 1 X p t) := by
  intro p ph
  rcases ((act p).mp ph).2 with ⟨t,tx,tag,_⟩ | ⟨t,tx,tag,_⟩
  · exact ⟨t,tx,.inl tag⟩
  · exact ⟨t,tx,.inr tag⟩

variable (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
    (act : Eg_active_d ω A X d b χ β F H) (app : Ra_append_d X H β P)
include Z ob lx ht act app

theoremₛ Eg_active_d.same_l : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x P) := by
  have cl := (ja_value_closed_l K ob lx).1
  have out : ¬ M.mem β X := fun h => KP.mem_irrefl_d k β ((ht β).mpr ⟨h,ob⟩)
  intro x xx
  apply Iff.trans _ (app.old_l (ja_value_trans_l K lx) out xx).symm
  constructor
  · intro xa
    obtain_dep ⟨p,px,tag⟩ := cl.tag_l k 0 xx
    exact ⟨p,(act.passive_l k px xx tag).mpr xa,tag⟩
  · rintro ⟨p,ph,tag⟩
    exact (act.passive_l k ((act p).mp ph).1 xx tag).mp ph

theoremₛ Eg_active_d.level_l : InnerModel.Ja_value_d P β X :=
  ja_value_congr_l K ob lx (act.same_l Z ob lx ht app)

theoremₛ Eg_active_d.entry_l (tx : M.mem t X) (code : Rd_quad_d t ξ γ a x) :
    Rd_entry_d β t P ↔ Eg_star_d ω A A d b χ β F ξ γ a x := by
  have cl := (ja_value_closed_l K ob lx).1
  have tr := ja_value_trans_l K lx
  have out : ¬ M.mem β X := fun h => KP.mem_irrefl_d k β ((ht β).mpr ⟨h,ob⟩)
  apply (app.row_l tr out k tx).trans
  constructor
  · rintro ⟨p,ph,tag⟩
    exact (act.star_l k ((act p).mp ph).1 tx tag tr code).mp ph
  · intro star
    obtain_dep ⟨p,px,tag⟩ := cl.tag_l k 1 tx
    exact ⟨p,(act.star_l k px tx tag tr code).mpr star,tag⟩

theoremₛ Eg_active_d.def_iff_l (hw : M.IsOmega ω) (hs : Spred_d I c X H R)
    (next : Ja_step_d P X Y) (dy : M.mem D Y) (dx : M.MemberSubset D X) (wd : M.MemberSubset W D) :
    M.mem W Y ↔ Ra_def_subset_d I ω c X D W := by
  have out : ¬ M.mem β X := fun h => KP.mem_irrefl_d k β ((ht β).mpr ⟨h,ob⟩)
  exact app.def_iff_l Z out act.tags_l hw ob (act.level_l Z ob lx ht app) ht hs next dy dx wd

omit app in
theoremₛ Eg_active_d.successor_l (hw : M.IsOmega ω) (hs : Spred_d I c X H R) :
    ∃ P Y, Ra_append_d X H β P ∧ InnerModel.Ja_value_d P β X ∧ Ja_step_d P X Y ∧
      ∀ W, M.MemberSubset W X → (M.mem W Y ↔ Ra_def_subset_d I ω c X X W) := by
  obtain_dep ⟨P,app⟩ := ra_append_exists_l Z X H β
  obtain_dep ⟨Y,next⟩ := ja_step_exists_l K P X
  exact ⟨P,Y,app,act.level_l Z ob lx ht app,next,fun _ sub =>
    act.def_iff_l Z ob lx ht app hw hs next (ja_step_spec_l K next).2.2 (fun _ h => h) sub⟩

end YesMetaZFC.SetTheory.LargeCardinal
