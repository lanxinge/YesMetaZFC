import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftTail
import YesMetaZFC.Model.SetTheory.EM.ShiftCount
import YesMetaZFC.SetTheory.Ideal.ShiftMinimum

/-! # 迭代终层中足以命中所有移位反拉闭集的小集合

根大小至多 κ 时，取支撑包含于 ω 的全部元素。每个反拉闭集中的
最小支撑都包含于 ω，所以这一份小集合同时适用于所有非空反拉闭集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_high_run_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω d X U θ T V B x δ : M.Domain}
variable {κ a b f g : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (r : Dj_high_run_m k d X U θ T V)
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
include hw wt reg r


/-- 略过一个空档后，一条足够晚的临界尾列逐点不动。 -/
theoremₛ fixed_tail_l (gap : Ot_shift_d I θ a b f) (move : Dj_seed_shift_d k θ T V B r.N f g) :
    ∃ E, Oc_club_d θ E ∧ ∀ i, M.mem i E → Rd_entry_d i i g := by
  obtain_dep ⟨L,club,fixed⟩ := oc_fixed_club_l C hw wt reg
  obtain_dep ⟨δ,dl,bd⟩ := club.2 b gap.2.1
  obtain_dep ⟨E,ce,tail⟩ := r.tail_club_l Z (club.1.1 δ dl)
  refine ⟨E,ce,?_⟩
  intro x xe
  obtain_dep ⟨i,id',ix⟩ := (tail x).mp xe
  have ii := fixed δ dl gap bd i (r.column.bound_l ix).1 id'
  exact move.2.2.2 i i x x ii ix ix

theoremₛ basis_l (inf : M.IsInfiniteCardinal I ω κ)
    (ux : M.MemberSubset U X) (small : M.CardinalLessOrEqual I X κ) :
    ∃ S, M.CardinalLessOrEqual I S κ ∧ M.MemberSubset S T ∧
      ∀ D, M.MemberSubset D T → (∃ x, M.mem x D) →
        (∀ g, Dj_base_d k θ T V θ T V g → (∀ z, M.mem z d → Rd_entry_d z z g) →
          (∃ E, Oc_club_d θ E ∧ ∀ i, M.mem i E → Rd_entry_d i i g) →
          ∀ x y, Rd_entry_d x y g → M.mem y D → M.mem x D) →
        ∃ x, M.mem x S ∧ M.mem x D := by
  have st := r.stage_l Z
  have leg := (r.leg_l Z).base_l Z ux
  have fn := (leg.1.inject_l Z).1
  obtainₛ B,ran := ⟪ranₛ(r.f)⟫ via fn
  have size := ZF.range_size_l I Z inf.1.1 small fn ran
  have root := (r.history.stages _ _ _ _ _ _ r.root).1
  have wb : M.MemberSubset ω B := fun z zw => (ran z).mpr
    ⟨z,leg.2.2.2 z (hw.subset_limitOrdinal k root.limit_l z zw)⟩
  obtain_dep ⟨S,sz,read⟩ := fs_term_bound_l Z hw inf r.column size inf.2
  obtain_dep ⟨G,code⟩ := fs_support_graph_l Z hw θ T r.N B
  refine ⟨S,sz,fun x xs => ((read x).mp xs).elim fun _ h => (h.2.bounds_l Z hw).1,?_⟩
  intro D dt ne back
  obtainₛ R,v := ⟪p ∈ 𝒫(θ) | ∃ x ∈ D, rd_entry0_sat_l(x,p,G)⟫
  have put {x p} (xd : M.mem x D) (xp : Rd_entry_d x p G) : M.mem p R :=
    (v p).mpr ⟨(((code x p).mp xp).bounds_l Z hw).2.2,x,xd,xp⟩
  have fam p (pr : M.mem p R) : Finite_d I ω p ∧ M.MemberSubset p θ := by
    obtain_dep ⟨_,x,_,xp⟩ := (v p).mp pr
    exact (((code x p).mp xp).bounds_l Z hw).2
  obtain_dep ⟨y,yd⟩ := ne
  obtain_dep ⟨p,term⟩ := r.history.term_l Z hw r.empty r.root r.tip r.leg r.res ran (dt y yd)
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  obtain_dep ⟨q,qr,qw⟩ := oc_support_min_l I Z hw reg wt zw (hw.isLimitOrdinal k)
    ⟨p,put yd ((code y p).mpr term)⟩ fam (by
      intro i l f p _ gap pr av
      obtain_dep ⟨_,x,xd,xp⟩ := (v p).mp pr
      obtain_dep ⟨g,move⟩ := r.history.seed_shift_l Z r.empty r.root r.tip r.leg ux r.length reg r.res ran gap
      have act := move.action_l Z st leg.2.1 hw wb r.column gap code
      obtain_dep ⟨u,t,ut,ux',im⟩ := act.pull xp av
      have low z (zd : M.mem z d) := move.2.2.1 z ((ran z).mpr ⟨z,leg.2.2.2 z zd⟩)
      have ud := back g (move.base_l Z st leg.2.1) low (r.fixed_tail_l C hw wt reg gap move) u x ux' xd
      exact ⟨t,put ud ut,im⟩)
  obtain_dep ⟨_,x,xd,xq⟩ := (v q).mp qr
  exact ⟨x,(read x).mpr ⟨q,qw,(code x q).mp xq⟩,xd⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_high_run_m
