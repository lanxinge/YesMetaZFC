import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveSuccessor

/-! # 被动序列记录的精确出现层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y a V t p η B L W K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 记录 p 的两个坐标是本行的真实高度 L 及一个旧对象 t。
若 p 第一次出现在 η 的后继层，层号就只能是 L。 -/
theoremₛ eg_appearance_l (ol : M.IsOrdinal L) (lx : InnerModel.Ja_value_d B L X)
    (ht : Ra_height_d L X) (tx : M.mem t X) (tag : KPair_d M p L t)
    (oe : M.IsOrdinal η) (lv : InnerModel.Ja_value_d B η V)
    (step : Ja_step_d B V W) (pw : M.mem p W) (out : ¬ M.mem p V) : η = L := by
  rcases KP.ordinal_trichotomy_l k oe ol with eq | lt | gt
  · exact eq
  · have px := (ja_value_equation_l K lx p).mpr ⟨η,lt,V,lv,W,step,pw⟩
    have inside := (tag.mem_l M (ja_value_trans_l K lx) px).1
    exact (KP.mem_irrefl_d k L ((ht L).mpr ⟨inside,ol⟩)).elim
  have l := ja_value_ordinals_l K oe lv _ gt
  have tv := ja_value_mono_l K (oe.transitive _ gt) lx lv _ tx
  exact (out ((ja_value_closed_l K oe lv).1 .opair L t L l tv l p (rd_opair_value_l Z.1 tag))).elim

include Z in
/-- 向前方向也成立。新标号和旧数据在一次追加后就都属于后继层。 -/
theoremₛ eg_appears_l (ol : M.IsOrdinal L) (lx : InnerModel.Ja_value_d B L X)
    (ht : Ra_height_d L X) (tx : M.mem t X) (tag : KPair_d M p L t)
    (step : Ja_step_d B X W) : M.mem p W ∧ ¬ M.mem p X := by
  haveₛ⟨a,oa,succ⟩ := KP.ordinal_successor_l k ol
  haveₛ⟨Y,ly⟩ := ja_value_exists_l K B a
  obtain rfl := ja_step_unique_l K (ja_successor_l K ol succ lx ly) step
  have l := ja_value_ordinals_l K oa ly L succ.predecessor_mem
  have spec := ja_step_spec_l K step
  exact ⟨spec.1.1 .opair L t L l (spec.2.1 _ tx) l p (rd_opair_value_l Z.1 tag),
    fun px => KP.mem_irrefl_d k _ ((ht L).mpr ⟨(tag.mem_l M (ja_value_trans_l K lx) px).1,ol⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
