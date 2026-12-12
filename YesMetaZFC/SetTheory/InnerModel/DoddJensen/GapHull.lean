import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSegment

/-! # 第一处壳外关系的生成界

首个缺失后继必已含临界点。在这个后继中取 κ+1 和缺失关系生成的
规范壳，坍塌仍保持该关系。最小性迫使坍塌的层号等于后继本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ B j U Q : M.Domain} {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theorem Dj_hull_map_d.below_l {a X : M.Domain} (hw : M.IsOmega ω)
    (h : Dj_hull_map_d k ω μ δ κ B j Φ) (u : Ed_filter_d I j κ κ U)
    (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (low : ¬ M.mem κ X) :
    Jh_value_d a X ∧ M.mem X B := by
  obtain_dep ⟨V, v, ultra⟩ := h.measure_l Z hw
  have eq := ed_filter_unique_l I Z.1 v u
  subst V
  have none y (yx : M.mem y X) (yu : M.mem y U) : False := by
    apply low
    apply (ja_value_closed_l K oa lx).1 .union y y y yx yx yx κ
    intro i
    constructor
    · intro ik
      obtain_dep ⟨T, tu, gt⟩ := h.tails_l Z hw u i ik
      obtain_dep ⟨H, hu, hy, ht⟩ := ultra.base.meet y T yu tu
      obtain_dep ⟨x, xh⟩ := ultra.proper H hu
      exact ⟨x, hy x xh, gt x (ht x xh)⟩
    · rintro ⟨x, xy, ix⟩
      balance [h.limit.1.transitive, ultra.base.bounds]
  obtain_dep ⟨z, empty⟩ := KP.exists_empty k
  have jx := ja_empty_l K empty (ja_value_congr_l K oa lx (fun y hy => iff_of_false (none y hy) (empty y)))
  have kb := h.toLr_map_d.src_l h.move
  have ab : M.mem a B := by
    rcases KP.ordinal_trichotomy_l k oa h.limit.1 with eq | lt | gt
    · exact eq.symm ▸ kb
    · exact h.trans κ kb a lt
    · exact (low (ja_value_ordinals_l K oa lx κ gt)).elim
  let N := rt_model_l B h.toLr_map_d.ne_l
  let d : N.Domain := ⟨a, ab⟩
  obtain_dep ⟨Y, ly⟩ := jh_value_exists_l h.native d
  have out := ly.image_l Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l h.trans h.toLr_map_d.ne_l)
  have eq : Y.val = X := jh_value_unique_l K out jx
  exact ⟨jx, eq ▸ Y.property⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theorem Dj_hull_map_d.small_gap_l {T : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (h : Dj_hull_map_d k ω μ δ κ B j Φ) (u : Ed_filter_d I j κ κ U)
    (sq : M.IsCartesianProduct I Q κ κ) (no : ¬ Im_measurable_d Z)
    (sub : M.MemberSubset T B) (base : ∀ x, M.mem x B → L_d x →
      (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x T) :
    ∃ a X Y R s, M.IsOrdinal a ∧ Ja_value_d U a X ∧ Ja_step_d U X Y ∧
      (∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x T) ∧
      M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R T ∧
      (M.mem κ X → Dj_stage_d κ X U) ∧ M.mem κ Y ∧ M.CardinalLessOrEqual I Y μ ∧
      M.SuccessorOf s κ ∧ Ra_generated_d k ω U Y s R := by
  classical
  have wk : M.mem ω κ := by
    rcases (ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2 with eq | lt
    · exact eq.symm ▸ h.lower
    · exact h.limit.1.transitive μ h.lower ω lt
  obtain_dep ⟨a, X, Y, R, oa, lx, step, low, ry, rel, miss, st⟩ := h.gap_l Z hw u sq wk no sub
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨W, lw⟩ := ja_value_exists_l K U b
  have eq := ja_step_unique_l K step (ja_successor_l K oa ab lx lw)
  subst W
  have ky : M.mem κ Y := Classical.byContradiction fun n =>
    let cold := h.below_l Z hw u ob lw n
    miss (base R (h.trans Y cold.2 R ry) ⟨b, Y, ⟨ob, cold.1⟩, ry⟩ rel)
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (h.trans κ (h.toLr_map_d.src_l h.move))
  obtain_dep ⟨_, inj⟩ := h.size
  have size := ZF.exists_compositionInjection Z I inc inj
  obtain_dep ⟨d, D, od, db, ld, _, rd, dm, s, ks, gen⟩ := ja_subset_hull_l C hw inf h.limit.1 size
    (fun x hx => ((u x).mp hx).1) ob lw ky ry (rel.imp_right fun r => ⟨Q, sq, r⟩)
  have ad : M.mem a d := by
    rcases KP.ordinal_trichotomy_l k od oa with eq | lt | gt
    · exact (miss (low R (ja_value_unique_l K (eq ▸ ld) lx ▸ rd) rel)).elim
    · exact (miss (low R (ja_value_mono_l K (oa.transitive d lt) ld lx R rd) rel)).elim
    · exact gt
  have same := Z.1.eq_of_same_members d b fun i => Iff.intro (db i) (fun ib =>
    ((ab i).mp ib).elim (od.transitive a ad i) (fun id => (Z.1.eq_of_same_members i a id).symm ▸ ad))
  subst d
  have e := ja_value_unique_l K lw ld
  subst D
  exact ⟨a, X, Y, R, s, oa, lx, step, low, ry, rel, miss, st, ky, dm, ks, gen⟩

end YesMetaZFC.SetTheory.InnerModel
