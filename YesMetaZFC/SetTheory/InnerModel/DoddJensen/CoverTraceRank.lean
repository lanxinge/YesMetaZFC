import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstWindow

/-! # 实际内码窗口中最早的一次越界

F 的初始值、递推和 ω 上的全函数性一并保留。最小化的是内部秩，
不是从外部挑一张用于说明的公式。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω η E F H Y R a i n U V S : M.Domain}

structure Dj_trace_window_d (k : M.Models KP) (ω R E H Y F i n U V S : M.Domain) : Prop where
  run : ∃ P, M.IsSetFunctionFromTo (kp_pair_l k) F ω P
  zero : ∀ e, (∀ t, ¬ M.mem t e) → Rd_entry_d e H F
  advance : ∀ l r D W, M.SuccessorOf r l → Rd_entry_d l D F → Rd_entry_d r W F →
    Ra_micro_d R D W
  inside : ∀ l D, Rd_entry_d l D F → M.mem D Y ∧ M.TransitiveSet D
  history : ∀ l, M.mem l ω → M.mem l Y ∧ ∃ G, M.mem G Y ∧ M.IsRestrictionOf (kp_pair_l k) G F l
  cover : ∀ t, M.mem t Y ↔ ∃ l D, Rd_entry_d l D F ∧ M.mem t D
  index : M.mem n ω
  successor : M.SuccessorOf n i
  lower : Rd_entry_d i U F
  higher : Rd_entry_d n V F
  contains : M.MemberSubset H U
  prior : ∀ l, M.mem l n → ∀ D, Rd_entry_d l D F → ∀ t, M.mem t D → Dj_local_trace_d E t
  add : M.SuccessorOf S U
  good : ∀ t, M.mem t S → Dj_local_trace_d E t
  step : Ra_step_d R S V
  escape : ∃ t, M.mem t V ∧ ¬ Dj_local_trace_d E t

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ dj_trace_rank_l (hw : M.IsOmega ω) (tr : M.TransitiveSet E)
    (eh : M.MemberSubset E H) (th : M.TransitiveSet H) (step : Ja_step_d R H Y)
    (base : ∀ t, M.mem t H → Dj_local_trace_d E t)
    (outside : ∃ t, M.mem t Y ∧ ¬ Dj_local_trace_d E t) :
    ∃ F i n U V S, Dj_trace_window_d k ω R E H Y F i n U V S := by
  obtain_dep ⟨P,F,fn,zero,advance,inside,hist,cover⟩ := ja_step_finite_l Z hw th step
  obtain_dep ⟨t,ty,nt⟩ := outside
  obtain_dep ⟨l,W,lw,tw⟩ := (cover t).mp ty
  obtainₛ Q,read := ⟪r ∈ ω | ∃ D, rd_entry0_sat_l(r,D,F) ∧ ∃ x ∈ D, ¬ Dj_local_trace_d(E,x)⟫
  obtain_dep ⟨n,nq,minimal⟩ := KP.mem_minimal_exists_d k
    ⟨l,(read l).mpr ⟨fn.input_mem_of_pairMember lw,W,lw,t,tw,nt⟩⟩
  obtain_dep ⟨nw,V,nv,z,zv,bad⟩ := (read n).mp nq
  have nonempty : ∃ u, M.mem u n := by
    apply Classical.byContradiction
    intro empty
    have hv := fn.1.2 n H V (zero n fun u un => empty ⟨u,un⟩) nv
    exact bad (base z (hv.symm ▸ zv))
  obtain_dep ⟨i,iw,ni⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty Z hw nw nonempty
  obtain_dep ⟨U,_,iu⟩ := fn.2.2 i iw
  obtain_dep ⟨S,su,next⟩ := (ra_micro_iff_l k).mp (advance i n U V ni iu nv)
  have prior : ∀ r, M.mem r n → ∀ D, Rd_entry_d r D F → ∀ x, M.mem x D → Dj_local_trace_d E x := by
    intro r rn D rd x xd
    exact Classical.byContradiction fun no =>
      minimal r ((read r).mpr ⟨fn.input_mem_of_pairMember rd,D,rd,x,xd,no⟩) rn
  have hu : M.MemberSubset H U := by
    obtain_dep ⟨e,empty,ew⟩ := hw.1.1
    have inc := ZF.cc_increasing_of_successor_l I Z hw fn (fun j l X Y s jx ly =>
      (ra_micro_spec_l k (advance j l X Y s jx ly)).1)
    rcases KP.ordinal_trichotomy_l k ((hw.isOrdinal k).mem ew) ((hw.isOrdinal k).mem iw)
      with h | ei | ie
    · have eq := fn.1.2 e H U (zero e empty) (h.symm ▸ iu)
      exact eq ▸ fun _ u => u
    · exact inc e i H U ei (zero e empty) iu
    exact (empty i ie).elim
  exact ⟨F,i,n,U,V,S,⟨P,fn⟩,zero,advance,inside,hist,cover,nw,ni,iu,nv,hu,prior,su,
    dj_trace_successor_l Z tr (fun x xe => hu x (eh x xe)) (prior i ni.predecessor_mem U iu) su,
    next,z,zv,bad⟩

theoremₛ Dj_trace_window_d.operation_l (w : Dj_trace_window_d k ω R E H Y F i n U V S)
    (cl : Rd_closed_d E) (small : Dj_local_trace_d E R) :
    ∃ r x y z t, M.mem x S ∧ M.mem y S ∧ M.mem z S ∧ Rd_fun_d r x y z t ∧
      M.mem t V ∧ ¬ Dj_local_trace_d E t := by
  obtain_dep ⟨t,tv,fail⟩ := w.escape
  rcases (w.step t).mp tv with ts | ⟨r,x,y,z,xs,ys,zs,op⟩ | ⟨x,xs,cut⟩
  · exact (fail (w.good t ts)).elim
  · exact ⟨r,x,y,z,t,xs,ys,zs,op,tv,fail⟩
  exfalso
  apply fail
  intro D de B trace
  obtain_dep ⟨P,cp⟩ := ra_cut_exists_l k x D
  obtain_dep ⟨Q,cq⟩ := ra_cut_exists_l k R D
  apply dj_closed_cut_l Z cl (small D de Q cq) (w.good _ xs D de P cp)
  apply ra_cut_iff_l.mpr
  intro u
  rw [ra_cut_iff_l.mp trace u,ra_cut_iff_l.mp cp u,ra_cut_iff_l.mp cq u,ra_cut_iff_l.mp cut u]
  exact ⟨fun ⟨ud,ux,ur⟩ => ⟨⟨ud,ux⟩,ud,ur⟩,fun ⟨⟨ud,ux⟩,_,ur⟩ => ⟨ud,ux,ur⟩⟩

end YesMetaZFC.SetTheory.InnerModel
