import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestAgreement

/-! # 有限幂测试一致的最大初段
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S d γ f g P i y a b A n h D q L U W N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (ol : M.IsOrdinal L)
    (dl : M.mem d L) (lx : InnerModel.Ja_value_d P L X) (ht : Ra_height_d L X)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d P γ N) (acc : Ra_acceptable_d k P γ)
include Z hw ld ol dl lx ht og ln acc

omit ln in
/-- 首次出现新 d 子集的前一层仍和 X 在每个有限幂上一致。
等号情形直接用同层，严格在上时利用没有压缩图。 -/
theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ra_power_cut_d.tests_l
    (ag : M.mem a γ) (cut : Ra_power_cut_d P L X d a U) : Ea_agree_d ω d X U := by
  have oa := cut.ordinal
  have lu := cut.level
  rcases KP.ordinal_trichotomy_l k ol oa with eq | la | al
  · subst a
    obtain rfl := ja_value_unique_l K lx lu
    exact fun _ _ _ _ _ _ => Iff.rfl
  · have ll := ht.nonempty_limit_l Z ol lx ((ht _).mp dl).1
    have inside := ja_value_ordinals_l K oa lu _ la
    have du := ja_value_trans_l K lu _ inside _ dl
    have accept : Ra_acceptable_d k P a := fun i h => acc i (og.transitive _ ag _ h)
    apply (eg_tests_iff_l Z hw ld ol dl lx ht oa lu inside accept).mpr
    rintro ⟨f,fu,inj⟩
    haveₛ⟨g,gu,fn,onto,_⟩ := ja_retract_l Z oa lu du inside ⟨d,dl⟩ fu ((co_inj0_iff_l k).mp inj)
    exact cut.no_collapse_l Z hw ol lx ll ht dl gu fn onto
  exact (KP.mem_irrefl_d k a (cut.above _ al)).elim

/-- 若前驱能把旧行号 L 压到新临界点 d，求出仍能使用同一测试域的
最大 Jensen 初段 U。任何越过 U 的层都有额外测试，连整层本身也不例外。 -/
theoremₛ eg_last_tests_l (inside : M.mem L N) (num : Ra_number_d d N L) :
    ∃ a U W, M.mem a γ ∧ Ra_first_power_d P L X d a U W ∧
      (∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f U d) ∧
      Ea_agree_d ω d X U ∧
      ∀ b Y, M.IsOrdinal b → M.MemberSubset L b → InnerModel.Ja_value_d P b Y →
        (Ea_agree_d ω d X Y ↔ M.MemberSubset b a) := by
  have ll := ht.nonempty_limit_l Z ol lx ((ht _).mp dl).1
  have lg := (ht.inside_l Z ol lx ol og ln inside).1
  haveₛ⟨f,fn,inj⟩ := num
  haveₛ⟨g,gn,fun',onto,_⟩ := ja_retract_l Z og ln (ja_value_trans_l K ln _ inside _ dl)
    inside ⟨d,dl⟩ fn ((co_inj0_iff_l k).mp inj)
  haveₛ⟨a,U,W,ag,first⟩ := ja_first_collapse_l Z hw ol lx ll ht dl og ln lg gn fun' onto
  have same := first.toRa_power_cut_d.tests_l Z hw ld ol dl lx ht og acc ag
  have du := ja_value_ordinals_l K first.ordinal first.level _ (first.above _ dl)
  haveₛ⟨D,dw,sub,miss⟩ := first.fresh
  haveₛ⟨h,hw',small⟩ := acc a ag U W first.level first.step d
    ((ja_step_spec_l K first.step).2.1 _ du) ld.1 ⟨D,dw,miss,sub⟩
  refine ⟨a,U,W,ag,first,⟨h,hw',small⟩,same,fun b Y ob lb ly => ?_⟩
  constructor
  · intro agree
    rcases KP.ordinal_trichotomy_l k ob first.ordinal with eq | lt | ab
    · exact eq ▸ fun _ h => h
    · exact first.ordinal.transitive _ lt
    have ll' := KP.ordinal_mem_transitive_of_subset_l k ol first.ordinal first.above ob.transitive ab
    have y := ja_value_ordinals_l K ob ly _ ll'
    have dy := ja_value_trans_l K ly _ y _ dl
    have hy := (ja_value_equation_l K ly h).mpr ⟨a,ab,U,first.level,W,first.step,hw'⟩
    have lu : M.MemberSubset L U := fun _ h => ja_value_ordinals_l K first.ordinal first.level _ (first.above _ h)
    haveₛ⟨q,qy,lq⟩ := ja_restrict_injection_l Z ob ly hy y dy small lu
    haveₛ⟨n,S,A,nw,_,sp,ad,ay,out,_⟩ := eg_test_escape_l Z hw ld ol dl lx ht ob ly y
      ⟨q,qy,(co_inj0_iff_l k).mpr lq⟩
    exact (out ((agree _ _ _ nw sp ad).mpr ay)).elim
  intro ba n S A nw sp ad
  exact ⟨ja_value_mono_l K lb lx ly _,fun ay =>
    (same _ _ _ nw sp ad).mpr (ja_value_mono_l K ba ly first.level _ ay)⟩

end YesMetaZFC.SetTheory.LargeCardinal
