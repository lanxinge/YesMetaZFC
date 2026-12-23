import YesMetaZFC.SetTheory.LargeCardinal.Extender.Shift
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRecovery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalFactor

/-! # 只扩大支撑长度的移位
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X j d f i x y a b n t h D F q p χ E L s T U : M.Domain}
variable {π K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 两个长度上的测度均来自同一图。取包含映射作为支撑变换，
测试本身即可作推送后的正集。 -/
theoremₛ Eg_trace_d.inclusion_l (small : Eg_trace_d ω d χ X j E)
    (big : Eg_trace_d ω d L X j F) (cl : M.MemberSubset χ L)
    (ident : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧ x = y) :
    ∃ s, Co_inj0_d χ L s ∧ (∀ i, M.mem i χ → Rd_entry_d i i s) ∧ Ew_push_d ω χ L E F π s := by
  haveₛ⟨s,fs,read⟩ := fn0_identity_l k χ
  have inj : Co_inj0_d χ L s := ⟨fs.mono_target_l cl,fun _ _ _ _ _ _ a b =>
    ((read _ _).mp a).2.trans ((read _ _).mp b).2.symm⟩
  refine ⟨s,inj,fun _ h => (read _ _).mpr ⟨h,rfl⟩,?_⟩
  intro n a b T U nw ha ab tu hit
  obtain ⟨tx,rfl⟩ := (ident _ _).mp tu
  have eq : a = b := by
    apply (ha.1.mono_target_l cl).ext_l Z.1 ab.1
    intro i ni
    haveₛ⟨x,xc,ix⟩ := ha.1.2.1 i ni
    exact ⟨x,ix,(ab.value_l ha.1 inj.1 ix).mpr ((read _ _).mpr ⟨xc,rfl⟩)⟩
  subst b
  exact ⟨T,(big n nw a (ew_move_inj_l k ha inj ab) T tx).mpr
    ((small n nw a ha T tx).mp hit),fun _ h => h⟩

/-- 源图和支撑图都逐点不动时，移位保留的是同一个三元组。
系数的定义域本来就是 d 的整个有限幂，重新限制不会漏掉任何有序对。 -/
theoremₛ Ew_move_d.unchanged_l (map : Ra_delta_map_d k X X π)
    (ident : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧ x = y)
    (cl : M.MemberSubset χ L) (fs : Fn0_d χ L s) (fix : ∀ i, M.mem i χ → Rd_entry_d i i s)
    (node : Eg_word_d ω X d χ X p) (dest : Eg_word_d ω X d L X q)
    (shift : Ew_move_d χ L d π s p q) : p = q := by
  haveₛ⟨n,a,f,tag,nw,inj,fx,D,sp,fn⟩ := id node
  have wide := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l cl),((co_inj0_iff_l k).mp inj).2⟩
  have np : Eg_word_d ω X d L X p := ⟨n,a,f,tag,nw,wide,fx,D,sp,fn⟩
  have comp : Cp0_d n χ L a s a := by
    refine ⟨wide.1,fun i ni => ?_⟩
    haveₛ⟨x,xc,ix⟩ := inj.1.2.1 i ni
    exact ⟨x,xc,x,cl _ xc,ix,fix _ xc,ix⟩
  have same : Ew_move_d χ L d π s p p := ⟨n,a,f,a,f,f,tag,tag,comp,(ident _ _).mpr ⟨fx,rfl⟩,
    fun t _ => (and_iff_right_of_imp fun h => (sp t).mp (fn.bound_l h).1).symm⟩
  exact same.unique_l k map fs node shift np dest

end YesMetaZFC.SetTheory.LargeCardinal
