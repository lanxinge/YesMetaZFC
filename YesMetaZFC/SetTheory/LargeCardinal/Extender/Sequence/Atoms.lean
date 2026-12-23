import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap

/-! # 支撑坐标上的两种原子测试
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e S j d P i a r δ V n h D F v α β E B L s T : M.Domain}
variable {U W ρ K : M.Domain}

variable (v : Bool) in
private set_predicate Eg_compare_d / eg_compare_m[v] (d i r D T) in M :=
  ⟪∀ s ∈ D, s ∈ T ↔ ea_test_sat_l[v] (d,i,r,s)⟫

private theoremₛ eg_compare_delta_l {l} (v : Bool) (d i r D T : Term l) :
    (eg_compare_m v d i r D T).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (ea_test_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在有限幂上分离出两个坐标相等或满足隶属关系的测试。
测试本身留在低层，是否命中由支撑上的原子式精确决定。 -/
theoremₛ Es_family_d.comparison_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d P β V)
    (map : Ra_delta_map_d k V W j) (crit : Wd_crit_d I V j d e)
    (sub : M.MemberSubset L e) (fam : Es_family_d I j d L S F)
    (v : Bool) (nw : M.mem n ω) (fa : Fn0_d n L a)
    (au : Rd_entry_d a U F) (ia : Rd_entry_d i α a) (ra : Rd_entry_d r δ a) :
    ∃ T, M.mem T V ∧ (∀ s, M.mem s T ↔ Fn0_d n d s ∧ Ea_test_d v d i r s) ∧
      (M.mem T U ↔ if v then α = δ else M.mem α δ) := by
  have src := ja_generated_source_l Z hw ob lv crit.source
  haveₛ⟨D,E,dv,sp,de,high⟩ := src.spaces_l Z hw map crit.image nw
  have nd := hw.subset_limitOrdinal k (crit.limit_l Z map) n nw
  have ii := crit.fixed i (crit.ordinal.transitive _ nd _ (fa.bound_l ia).1)
  have rr := crit.fixed r (crit.ordinal.transitive _ nd _ (fa.bound_l ra).1)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ea_test_m v (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ ea_test_delta_l .. }
  let ρ := envₛ[r,i,d]
  have sat s : φ.toUnarySchema.denote ρ s ↔ Ea_test_d v d i r s := readₛ ea_test_sat_l Z.1 ..
  have iv := map.inject.1.input_mem_of_pairMember ii
  have rv := map.inject.1.input_mem_of_pairMember rr
  haveₛ⟨T,tv,cut⟩ := ja_separation_l Z ob lv dv φ ρ (by rowₛ [crit.source])
  have old : Eg_compare_d v d i r D T := fun s sd => (cut s).trans ((and_iff_right sd).trans (sat s))
  haveₛ⟨B,_,tb⟩ := map.inject.1.2.2 _ tv
  have new : Eg_compare_d v e i r E B := by
    transferₛ from old via map.delta using [crit.image,ii,rr,de,tb,eg_compare_delta_l] reading eg_compare_sat_l
  have bound : M.MemberSubset T D := fun s h => ((cut _).mp h).1
  have fa' := fa.mono_target_l sub
  exact ⟨T,tv,fun s => (cut s).trans (and_congr (sp s) (sat s)),
    (ed_filter_member_l I map.inject.1.1 (fam.filter_l Z sp fa au) bound tb).trans
      ((new a ((high a).mpr fa')).trans (ea_test_read_l v fa' ia ra))⟩

end YesMetaZFC.SetTheory.LargeCardinal
