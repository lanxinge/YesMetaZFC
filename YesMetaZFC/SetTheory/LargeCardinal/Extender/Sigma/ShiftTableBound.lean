import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTableNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum

/-! # 低界理论代表的坍塌值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d γ g P i x y a r A V z t H D F q p : M.Domain}
variable {u w E J L T c' U G A' θ R' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M}
include Z

/-- 名字在所有低界输入上给真表，则其坍塌值就是相应理论。
从 a ∈ j(γ) 只推出一个正条件上的界，足以应用逐点理论传递。 -/
theoremₛ Ej_table_d.collapse_l (src : Eu_quot_d k ω c X A R d H P L F G V U J c' A' R' g)
    (diag : Ew_diag_d d L J j) (keep : Eu_preserve_d ω d L F J E θ D)
    (sub : M.MemberSubset γ θ) (gu : Rd_entry_d γ u j) (au : M.mem a u)
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) (rt : Rd_entry_d r T J)
    (tab : Ej_table_d d L E γ p q r) : Rth_at_d D a x T := by
  haveₛ⟨t,tu,ct⟩ := diag gu
  haveₛ⟨_,_,oa,lx,old⟩ := src.order
  have hw := src.source.omega
  have sep := src.source.separates_l Z src.measures oa lx old
  have hit := (ew_cmp_iff_l false).mp ((src.raw.member_l Z hw src.measures sep src.collapse pa tu).mp au)
  refine keep _ _ _ _ _ _ pa qx rt (eu_hit_l.mpr (hit.mono_l ?_))
  intro w fw bound i y z pi qy rz
  have ig : M.mem i γ := bound _ _ pi (ct _ fw)
  exact ⟨sub _ ig,tab w fw i y z pi qy rz ig⟩

end YesMetaZFC.SetTheory.LargeCardinal
