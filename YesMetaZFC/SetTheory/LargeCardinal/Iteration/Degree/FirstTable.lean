import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.System

/-! # 一级理论在极限处逐条恢复
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i a b A V n z t h H q p : M.Domain}
variable {u m B Q T U G T' a' ρ p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 极限处的整张一级理论准确，当且仅当每个后站都读到准确理论。
目标的每个新条目只需与原参数在一处后站会合。 -/
theoremₛ Ild_limit_d.master_l (hw : M.IsOmega ω)
    (leg : Ild_leg_d H P i X A f) (sy : Spred_d I e Y B S)
    (aa : Rd_entry_d a a' f) (pp : Rd_entry_d p p' f) (tt : Rd_entry_d T T' f) :
    Ra_mc_d k ω e Y a' p' T' ↔
      ∀ t U C g j c R b q V, Ild_leg_d H P t U C g → It_map_d G i t j →
        Spred_d I c U C R → Rd_entry_d a b j → Rd_entry_d p q j → Rd_entry_d T V j →
          Ra_mc_d k ω c U b q V := by
  haveₛ⟨_,ob,ly⟩ := sys.level
  have cy := ja_value_closed_l K ob ly
  constructor
  · intro tab t U C g j c R b q V later edge su ab pq tv
    haveₛ⟨_,oc,lu⟩ := (sys.leg later).1
    have m := sys.elementary_l Z later su sy
    exact m.mc_preimage_l Z hw oc lu ob ly su sy (ja_value_closed_l K oc lu) cy
      (sys.commutes_l Z leg later edge ab aa) (sys.commutes_l Z leg later edge pq pp)
      (sys.commutes_l Z leg later edge tv tt) tab
  intro all
  haveₛ⟨_,_,_,_,_,_,_,first⟩ := sys.leg leg
  have fn := first.inject.1
  have read z (zy : M.mem z Y) : M.mem z T' ↔ Ra_mc_row_d k ω e Y a' p' z := by
    haveₛ⟨t,U,C,g,j,u,later,edge,uz⟩ := sys.later leg z zy
    haveₛ⟨⟨_,oc,lu⟩,c,R,_,_,su,_,_⟩ := sys.leg later
    have map := sys.elementary_l Z later su sy
    haveₛ⟨⟨_,_,_,_,_,_,step⟩,_⟩ := sys.link leg later edge
    haveₛ⟨b,_,ab⟩ := step.inject.1.2.2 _ (fn.input_mem_of_pairMember aa)
    haveₛ⟨q,_,pq⟩ := step.inject.1.2.2 _ (fn.input_mem_of_pairMember pp)
    haveₛ⟨V,_,tv⟩ := step.inject.1.2.2 _ (fn.input_mem_of_pairMember tt)
    have tab := all _ _ _ _ _ _ _ _ _ _ later edge su ab pq tv
    have mem := (map.s0_l I).mem_l k su sy uz (sys.commutes_l Z leg later edge tv tt)
    exact mem.symm.trans ((tab u).trans (map.mc_row_l Z hw oc lu ob ly su sy
      (ja_value_closed_l K oc lu) cy (sys.commutes_l Z leg later edge ab aa)
      (sys.commutes_l Z leg later edge pq pp) uz))
  haveₛ⟨Q,tab⟩ := ra_mc_exists_l Z (c := e) (C := Y) (ρ := a') (p := p') hw
  haveₛ⟨n,zero,_⟩ := hw.1.1
  have ax := fn.output_mem_of_pairMember aa
  have tr := ja_value_trans_l K ly
  have base : Rth_table_d k ω e Y a' n a' p' Q := .inl ⟨zero,tab⟩
  have sub := base.bounded_l Z hw cy.1 (ja_nat_subset_l Z hw ly ax) (tr _ ax)
  exact fun z => ⟨fun h => (read _ (tr _ (fn.output_mem_of_pairMember tt) _ h)).mp h,
    fun h => (read _ (sub _ ((tab _).mpr h))).mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
