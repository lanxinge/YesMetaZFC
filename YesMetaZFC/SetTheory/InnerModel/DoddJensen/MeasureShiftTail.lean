import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRun
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClubTrace

/-! # 临界尾列和统一的移位界

一个终层参数的任一有限支撑都给出一道界。以后才开始的任意空档移位均固定该参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_high_run_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω d X U θ T V B x δ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (r : Dj_high_run_m k d X U θ T V)
include r

theoremₛ inject_l : M.IsSetInjectionFromTo I r.N θ θ := by
  refine ⟨fn0_function_l k r.column,?_⟩
  intro i j x ix jx
  rcases (r.stage_l Z).ordinal.compare_eq_l Z.1 (r.column.bound_l ix).1 (r.column.bound_l jx).1 with
    eq | ij | ji
  · exact eq
  · exact (KP.mem_irrefl_d k x (r.inc_l Z ij ix jx)).elim
  · exact (KP.mem_irrefl_d k x (r.inc_l Z ji jx ix)).elim

theoremₛ tail_club_l (dt : M.mem δ θ) :
    ∃ D, Oc_club_d θ D ∧ ∀ y, M.mem y D ↔ ∃ i, ¬ M.mem i δ ∧ Rd_entry_d i y r.N := by
  have lim := (r.stage_l Z).limit_l
  obtain_dep ⟨_,C,cof,norm,ran,read⟩ := r.history.critical_sequence_l Z lim r.tip.1
  have c := oc_normal_range_club_l I Z cof norm ran
  obtain_dep ⟨a,at',da⟩ := r.column.2.1 δ dt
  obtainₛ D,q := ⟪y ∈ C | y ∉ a⟫
  have sub : M.MemberSubset D C := fun y h => ((q y).mp h).1
  refine ⟨D,⟨⟨fun y h => c.1.1 y (sub y h),?_⟩,?_⟩,?_⟩
  · intro y yt acc
    obtain_dep ⟨x,xy,xd⟩ := acc.1
    have u : Oc_acc_d C y := ⟨⟨x,xy,sub x xd⟩,fun z zy =>
      (acc.2 z zy).imp fun v h => ⟨h.1,h.2.1,sub v h.2.2⟩⟩
    exact (q y).mpr ⟨c.1.2 y yt u,fun ya => ((q x).mp xd).2 ((lim.1.mem at').transitive y ya x xy)⟩
  · intro y yt
    have get z (zt : M.mem z θ) (yz : y = z ∨ M.mem y z) (az : a = z ∨ M.mem a z) :
        ∃ x, M.mem x D ∧ M.mem y x := by
      obtain_dep ⟨x,xc,zx⟩ := c.2 z zt
      have up w (h : w = z ∨ M.mem w z) :=
        h.elim (fun e => e.symm ▸ zx) ((lim.1.mem (c.1.1 x xc)).transitive z zx w)
      exact ⟨x,(q x).mpr ⟨xc,fun xa => KP.mem_irrefl_d k a ((lim.1.mem at').transitive x xa a (up a az))⟩,up y yz⟩
    rcases lim.1.compare_eq_l Z.1 yt at' with eq | ya | ay
    · exact get a at' (.inl eq) (.inl rfl)
    · exact get a at' (.inr ya) (.inl rfl)
    · exact get y yt (.inl rfl) (.inr ay)
  · intro y
    refine (q y).trans ⟨?_,?_⟩
    · rintro ⟨yc,ya⟩
      obtain_dep ⟨i,it,iy⟩ := (read y).mp yc
      have tag := (r.res.2 i y).mpr ⟨it,iy⟩
      exact ⟨i,fun id' => ya (r.inc_l Z id' tag da),tag⟩
    · rintro ⟨i,id',iy⟩
      refine ⟨(read y).mpr ⟨i,(r.res.2 i y).mp iy⟩,fun ya => ?_⟩
      rcases lim.1.compare_eq_l Z.1 (r.column.bound_l iy).1 dt with eq | lt | gt
      · exact KP.mem_irrefl_d k a ((r.inject_l Z).1.1.2 δ y a (eq ▸ iy) da ▸ ya)
      · exact id' lt
      · exact KP.mem_irrefl_d k a ((lim.1.mem at').transitive y ya a (r.inc_l Z gt da iy))

theoremₛ threshold_l (hw : M.IsOmega ω) (ux : M.MemberSubset U X) (ran : M.IsRangeOf I B r.f)
    (xt : M.mem x T) :
    ∃ δ, M.mem δ θ ∧ ∀ ⦃i j f g⦄, M.mem δ i → Ot_shift_d I θ i j f →
      Dj_seed_shift_d k θ T V B r.N f g → Rd_entry_d x x g := by
  have st := r.stage_l Z
  have root := (r.history.stages _ _ _ _ _ _ r.root).1
  have wb : M.MemberSubset ω B := fun n nw => (ran n).mpr
    ⟨n,r.history.fixed_l Z r.leg r.root.1 (hw.subset_limitOrdinal k root.limit_l n nw)⟩
  obtain_dep ⟨S,code⟩ := fs_support_graph_l Z hw θ T r.N B
  obtain_dep ⟨p,term⟩ := r.history.term_l Z hw r.empty r.root r.tip r.leg r.res ran xt
  obtain ⟨_,fin,pt⟩ := term.bounds_l Z hw
  have bound : ∃ δ, M.mem δ θ ∧ ∀ t, M.mem t p → M.mem t δ ∨ t = δ := by
    by_cases ne : ∃ z, M.mem z p
    · obtain_dep ⟨δ,dp,top⟩ := ZF.finite_max_l I Z hw st.ordinal fin pt ne
      exact ⟨δ,pt δ dp,top⟩
    obtain_dep ⟨δ,dt⟩ := st.limit_l.2.1
    exact ⟨δ,dt,fun t tp => (ne ⟨t,tp⟩).elim⟩
  obtain_dep ⟨δ,dt,top⟩ := bound
  refine ⟨δ,dt,?_⟩
  intro i j f g di s move
  have act := move.action_l Z st ((r.leg_l Z).base_l Z ux).2.1 hw wb r.column s code
  have oi := st.ordinal.mem (st.ordinal.transitive j s.2.1 i s.1)
  exact act.fixed ((code x p).mpr term) fun z zp => s.fix_l I
    ((top z zp).elim (oi.transitive δ di z) (fun e => e.symm ▸ di))

end YesMetaZFC.SetTheory.InnerModel.Dj_high_run_m
