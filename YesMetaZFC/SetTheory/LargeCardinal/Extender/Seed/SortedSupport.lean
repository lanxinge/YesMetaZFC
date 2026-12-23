import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Family
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrder

/-! # 任意支撑到递增支撑的重编号
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e S j d f i x y a b r n t h H q p m s K ℓ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 先对支撑的值域递增编号，再用位置图 q 还原原来的顺序和重复。
支撑长度指模型内部的有限序数。 -/
theoremₛ eo_sort_l (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ) (nw : M.mem n ω)
    (fa : Fn0_d n ℓ a) :
    ∃ m b q, M.mem m ω ∧ Co_inj0_d m ℓ b ∧ M.IsIncreasingOrdinalSequence I b m ∧
      Fn0_d n m q ∧ Cp0_d n m ℓ q b a ∧
      ∀ i x, Rd_entry_d i x b → ∃ j, Rd_entry_d j x a := by
  haveₛ⟨S,ran,small,sub⟩ := eg_range_l Z hw nw fa
  have fs : Fn0_d n S a := fa.retarget_l (fun i x h => (ran x).mpr ⟨i,h⟩)
  haveₛ⟨m,b,mw,bj,inc⟩ := nm_support_order_l Z hw ol small sub
  obtainₛ f,inv,swap := ⟪invₛ(b)⟫
  have ff := fn0_of_function_l k inv.1.1
  haveₛ⟨q,cp⟩ := cp0_exists_l k fs ff
  refine ⟨m,b,q,mw,(co_inj0_iff_l k).mpr ⟨bj.1.1.mono_target_l I sub,bj.1.2⟩,inc,cp.1,⟨fa,?_⟩,
    fun i x ix => (ran x).mp (bj.1.1.output_mem_of_pairMember ix)⟩
  intro i hi
  haveₛ⟨x,xs,ix⟩ := fs.2.1 i hi
  haveₛ⟨j,jm,xj⟩ := ff.2.1 x xs
  exact ⟨j,jm,x,sub _ xs,(cp.value_l fs ff ix).mpr xj,(swap x j).mp xj,ix⟩

/-- 全局赋值在已排序的支撑上产生递增的测试列。 -/
theoremₛ Eo_on_d.increasing_l (od : M.IsOrdinal d) (fn : Fn0_d n ℓ a)
    (inc : M.IsIncreasingOrdinalSequence I a n) (p : Eo_on_d d ℓ H a e)
    (comp : Cp0_d n ℓ d a e t) :
    Fn0_d n H t ∧ M.IsIncreasingOrdinalSequence I t n := by
  have ft := fn0_function_l k comp.1
  constructor
  · apply comp.1.retarget_l
    intro i x ix
    haveₛ⟨r,ir,rx⟩ := (comp.entry_l fn p.1).mp ix
    exact (p.2 i r x ir rx).1
  refine ⟨⟨⟨inc.1.1.1,ft.1,ft.2.1⟩,fun _ _ _ h => od.mem (comp.1.bound_l h).2⟩,?_⟩
  intro i hi j hj ij x y ix jy
  haveₛ⟨r,ir,rx⟩ := (comp.entry_l fn p.1).mp ix
  haveₛ⟨s,js,sy⟩ := (comp.entry_l fn p.1).mp jy
  exact (p.2 i r x ir rx).2 j s y js sy (inc.2 i hi j hj ij r s ir js)

end YesMetaZFC.SetTheory.LargeCardinal
