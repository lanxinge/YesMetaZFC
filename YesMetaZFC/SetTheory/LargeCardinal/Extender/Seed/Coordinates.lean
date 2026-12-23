import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Separation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedMeasure

/-! # 单种子测试的公共坐标
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e j d f i x y z h q L K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 把 d 放在第零位，其余位置保留原序数。所有前缀都是无重复支撑。 -/
theoremₛ es_seed_line_l (wd : M.mem ω d)
    (ol : M.IsOrdinal L) (dl : M.mem d L) (zw : M.mem z ω) :
    ∃ f, M.IsSetInjectionFromTo I f ω L ∧ Rd_entry_d z d f := by
  have wl := ol.transitive _ dl _ wd
  have out (i) (iw : M.mem i ω) (eq : i = d) : False :=
    KP.mem_irrefl_d k d (eq ▸ (ol.mem dl).transitive _ wd _ iw)
  obtainₛ f,fn,read := ⟪i ∈ ω ↦ x ∈ L | (i = z ∧ x = d) ∨ (i ≠ z ∧ x = i)⟫ using I
  case total =>
    intro i _
    by_cases h : i = z
    · exact ⟨d,.inl ⟨h,rfl⟩⟩
    exact ⟨i,.inr ⟨h,rfl⟩⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rcases hy with ⟨q,rfl⟩ | ⟨q,rfl⟩ <;> first | rfl | contradiction
  case bound =>
    rintro i x iw (⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact dl
    exact ol.transitive _ wl _ iw
  refine ⟨f,⟨fn,?_⟩,(read z d).mpr ⟨zw,.inl ⟨rfl,rfl⟩⟩⟩
  intro i j x ix jx
  haveₛ⟨iw,hi⟩ := (read i x).mp ix
  haveₛ⟨jw,hj⟩ := (read j x).mp jx
  rcases hi with ⟨rfl,rfl⟩ | ⟨_,rfl⟩ <;> rcases hj with ⟨h,e⟩ | ⟨h,e⟩
  · exact h.symm
  · exact (out _ jw e.symm).elim
  · exact (out _ iw e).elim
  exact e

end YesMetaZFC.SetTheory.LargeCardinal
