import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSpace
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 有限序数支撑的共同细化

以实际值域的包含比较两份支撑。取支撑并的一份单射枚举，
再沿唯一的坐标映射拉回旧函数。允许长度为零。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

def Eg_sub_d (a b : M.Domain) : Prop :=
  ∀ i x, Rd_entry_d i x a → ∃ j, Rd_entry_d j x b

theoremₛ Eg_sub_d.trans_l (p : Eg_sub_d (M := M) a b) (q : Eg_sub_d (M := M) b c) :
    Eg_sub_d (M := M) a c :=
  fun i x h => (p i x h).elim fun j => q j x

include Z
theoremₛ eg_range_l (hw : M.IsOmega ω) (nw : M.mem n ω) (fn : Fn0_d n χ a) :
    ∃ B, M.IsRangeOf I B a ∧ Finite_d I ω B ∧ M.MemberSubset B χ := by
  obtainₛ B,ran := ⟪ranₛ(a)⟫ via fn0_function_l k fn
  have core := fn.retarget_l (C := B) (fun i x h => (ran x).mpr ⟨i,h⟩)
  have finite : Finite_d I ω n := ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  refine ⟨B,ran,ZF.finite_image_l I Z hw finite (fn0_function_l k core) ?_,?_⟩
  · exact fun x h => ((ran x).mp h).imp fun _ a => ⟨(fn.bound_l a).1,a⟩
  · exact fun x h => ((ran x).mp h).elim fun _ a => (fn.bound_l a).2

theoremₛ eg_joint_l (hw : M.IsOmega ω) (mw : M.mem m ω) (nw : M.mem n ω)
    (p : Fn0_d m χ a) (q : Fn0_d n χ b) :
    ∃ l c, M.mem l ω ∧ Co_inj0_d l χ c ∧ Eg_sub_d (M := M) a c ∧ Eg_sub_d (M := M) b c := by
  obtain_dep ⟨A,ra,fa,sub⟩ := eg_range_l Z hw mw p
  obtain_dep ⟨B,rb,fb,sub'⟩ := eg_range_l Z hw nw q
  obtainₛ D,both := ⟪A ∪ B⟫
  obtain_dep ⟨r,rw,small⟩ := ZF.finite_union_l I Z hw fa fb both
  obtain_dep ⟨l,c,lw,_,bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) rw small
  have inc : M.MemberSubset D χ := fun x h => ((both x).mp h).elim (sub x) (sub' x)
  have f := (fn0_of_function_l k bij.1.1).mono_target_l inc
  have cover x (xd : M.mem x D) := (bij.2 x xd).imp fun _ h => h.2
  exact ⟨l,c,lw,(co_inj0_iff_l k).mpr ⟨fn0_function_l k f,bij.1.2⟩,
    fun i x ix => cover x ((both x).mpr (.inl ((ra x).mpr ⟨i,ix⟩))),
    fun i x ix => cover x ((both x).mpr (.inr ((rb x).mpr ⟨i,ix⟩)))⟩

theoremₛ Eg_sub_d.map_l (p : Fn0_d m χ a) (q : Co_inj0_d n χ b) (sub : Eg_sub_d (M := M) a b) :
    ∃ h, Fn0_d m n h ∧ Cp0_d m n χ h b a := by
  have inj := (co_inj0_iff_l k).mp q
  obtainₛ (point) h,fn,read := ⟪i ∈ m ↦ j ∈ n | ∃ x, rd_entry0_sat_l(i,x,a) ∧ rd_entry0_sat_l(j,x,b)⟫ using I
  case value =>
    intro i im
    obtain_dep ⟨x,_,ix⟩ := p.2.1 i im
    obtain_dep ⟨j,jx⟩ := sub i x ix
    refine ⟨j,(q.1.bound_l jx).1,⟨x,ix,jx⟩,?_⟩
    chaseₛ
  refine ⟨h,fn0_of_function_l k fn,p,fun i im => ?_⟩
  chaseₛ

end YesMetaZFC.SetTheory.LargeCardinal
