import YesMetaZFC.SetTheory.KP.OrdinalLimit
import YesMetaZFC.SetTheory.Pmax.Iteration.OrdinalWindow
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 从固定原锚选择外层坏历史的统一秩域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (kp : M.Models KP) in
/-- 三个极限秩只用旧锚的局部下降秩作比较。正文不量化旧地面中的累积秩层。 -/
set_predicate Il_archive_budget_d / il_archive_budget_m (A ν μ θ) in M using kp :=
  ⟪(∃ T β F, il_rank_window_sat_l(A,T,β,F) ∧ β ∈ ν) ∧
    KP.limit0_sat_l(ν) ∧ ν ∈ μ ∧ KP.limit0_sat_l(μ) ∧ μ ∈ θ ∧ KP.limit0_sat_l(θ)⟫

/-- 在作辅助坍缩之前，旧地面已能给出满足预算公式的三个序数。 -/
theorem il_archive_budget_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (local_rank : Il_local_rank_d (M := M)) {ω : M.Domain} (hw : M.IsOmega ω) (A : M.Domain) :
    ∃ ν μ θ, Il_archive_budget_d A ν μ θ := by
  obtain_dep ⟨T,β,F,r⟩ := local_rank A
  obtain_dep ⟨ν,oν,βν⟩ := kp_ordinal_limit_above_l kp sep hw r.2.2.1
  obtain_dep ⟨μ,oμ,νμ⟩ := kp_ordinal_limit_above_l kp sep hw oν.1
  obtain_dep ⟨θ,oθ,μθ⟩ := kp_ordinal_limit_above_l kp sep hw oμ.1
  exact_pack ⟨ν,μ,θ,⟨T,β,F,r,βν⟩,oν,νμ,oμ,μθ,oθ⟩

/-- 检查像的成员没有新增值。用原实际下降图沿地面成员归纳，逐个把
    检查像装进对应的外层层级，因而任何满足预算公式的旧三元组都有效。 -/
theorem il_archive_budget_image_l (kp : M.Models KP) (Z : N.Models ZF) (wf : WellFounded M.mem)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {A ν μ θ : M.Domain} (hw : Il_archive_budget_d A ν μ θ) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ V U W, N.IsLimitOrdinal (e ν) ∧ V_d I (e ν) V ∧ N.mem (e A) V ∧
      N.mem (e ν) (e μ) ∧ N.IsLimitOrdinal (e μ) ∧ V_d I (e μ) U ∧
      N.mem (e μ) (e θ) ∧ N.IsLimitOrdinal (e θ) ∧ V_d I (e θ) W ∧
      N.MemberSubset (e A) W := by
  let kn := ZF.modelsKP Z
  let I := kp_pair_l kn
  obtain_dep ⟨⟨T,β,F,⟨aT,tr,oβ,fn,lower⟩,βν⟩,oν,νμ,oμ,μθ,oθ⟩ := hw
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei full
  have ord {x} (ox : M.IsOrdinal x) : N.IsOrdinal (e x) :=
    image_ordinal_l e ei full kp.1 (fun _ h => KP.mem_minimal_exists_d kn h) ox
  have lim {x} (ox : M.IsLimitOrdinal x) : N.IsLimitOrdinal (e x) := by
    obtain ⟨y,hy⟩ := ox.2.1
    refine ⟨ord ox.1,⟨e y,mem.mpr hy⟩,?_⟩
    intro y hy
    obtain ⟨x',hx',rfl⟩ := (full x y).mp hy
    obtain_dep ⟨z,hz,xz⟩ := ox.2.2 x' hx'
    exact ⟨e z,mem.mpr hz,mem.mpr xz⟩
  have place (x : M.Domain) : ∀ ξ, M.mem x T → Rd_entry_d x ξ F →
      ∀ B, V_d I (e ξ) B → N.MemberSubset (e x) B := by
    induction x using wf.induction with
    | h x ih =>
      intro ξ xT xξ B rank y hy
      obtain ⟨a,ax,rfl⟩ := (full x y).mp hy
      have aT := tr x xT a ax
      obtain_dep ⟨ζ,ζβ,aζ⟩ := fn.2.1 a aT
      have ζξ := lower a aT x xT ζ ζβ ξ (fn.bound_l xξ).2 ax aζ xξ
      obtain ⟨C,rankC⟩ := ZF.v_exists_l I Z (ord (oβ.mem ζβ))
      exact (ZF.v_unfold_l I Z rank (e a)).mpr ⟨e ζ,C,mem.mpr ζξ,rankC,ih a ax ζ aT aζ C rankC⟩
  obtain ⟨V,rV⟩ := ZF.v_exists_l I Z (ord oν.1)
  obtain ⟨U,rU⟩ := ZF.v_exists_l I Z (ord oμ.1)
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z (ord oθ.1)
  obtain_dep ⟨ξ,ξβ,aξ⟩ := fn.2.1 A aT
  obtain ⟨B,rB⟩ := ZF.v_exists_l I Z (ord (oβ.mem ξβ))
  have aV := (ZF.v_unfold_l I Z rV (e A)).mpr
    ⟨e ξ,B,mem.mpr (oν.1.transitive β βν ξ ξβ),rB,place A ξ aT aξ B rB⟩
  have νθ := oθ.1.transitive μ μθ ν νμ
  have sub := ZF.v_mono_l I Z rV rW ((ord oθ.1).transitive.memberSubset (mem.mpr νθ))
  exact_pack ⟨V,U,W,lim oν,rV,aV,mem.mpr νμ,lim oμ,rU,mem.mpr μθ,lim oθ,rW,
    (v_transitive_l I rW) (e A) (sub _ aV)⟩

end YesMetaZFC.SetTheory.Pmax
