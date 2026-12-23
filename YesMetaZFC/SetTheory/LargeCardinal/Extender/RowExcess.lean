import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OwnerSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion

/-! # 可压小行长与主测度正集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c S d γ f g a A n z h F B L Q T U N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在 d 上可编号的行长层无法容纳整行的全部主测度正集。
取一个实际非空的一元测试，连同命中它的主支撑。 -/
theoremₛ It_local_d.excess_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (code : Smem_d I c N S) (loc : It_local_d I ω N S d L F)
    (lx : InnerModel.Ja_value_d B L X) (ht : Ra_height_d L X)
    (dl : M.mem d L) (num : Ra_number_d d N L) :
    ∃ n a U A, Num_d 1 n ∧ Fn0_d n d a ∧ Rd_entry_d a U F ∧
      M.mem A U ∧ M.mem a A ∧ M.mem A N ∧ ¬ M.mem A X := by
  have tr := ja_value_trans_l K ln
  have ol := (loc.ordinals_l k tr ⟨c,code⟩).2
  haveₛ⟨n,T,A,nw,one,sp,sub,an,miss,a,am⟩ :=
    eg_test_escape_l Z hw ld ol dl lx ht og ln loc.2.2.1 num
  haveₛ⟨U,au,hit⟩ := loc.principal_hit_l Z tr code nw sp an sub am
  exact ⟨n,a,U,A,one,(sp _).mp (sub _ am),au,hit,am,an,miss⟩

end YesMetaZFC.SetTheory.LargeCardinal
