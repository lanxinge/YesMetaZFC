import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLine
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseRestore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer

/-! # 首只遗漏短鼠在有限步内越过 η

若全部有限站的临界点都低于 η，双链就捕获整列。尾段判定先把极限层放回 B，
从该层恢复原鼠即与遗漏矛盾。最后在同一条历史上取第一个达到 η 的下标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η τ S T s B p : M.Domain} {Φ : List Lr_formula}

structure Dj_moved_d (k : M.Models KP) (ω η s n d X U : M.Domain) : Prop where
  finite : M.mem n ω
  station : Dj_mouse_at_d k s n d X U
  above : M.MemberSubset η d
  before : ∀ ⦃i a Y V⦄, M.mem i n → Dj_mouse_at_d k s i a Y V → M.mem a η

variable (k : M.Models KP) in
set_predicate Dj_move_rules_d / dj_move_rules_m (ω) in M using k,k.1 :=
  ⟪Dj_tail_rules_d(ω) ∧ Dj_restore_d(ω)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (top : Lr_map_d k ω B p Φ)
  (no : ¬ Im_measurable_d Z)
  (read : (⟨1,dj_move_rules_m .newest,by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
local_alias "N" => rt_model_l B top.ne_l
local_alias "l" => (KPi.models_iff_l.mp top.native).1
local_alias "o" => (⟨ω,top.omega⟩ : N.Domain)
include hw top no read

private theoremₛ lr_move_rules_l : Dj_move_rules_d l o := by
  let ρ : Env N 1 := ⟨fun _ => o,fun _ => o⟩
  let ξ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have eq := top.sat_l Z hw read ρ ξ (fun _ => top.omega_l Z hw)
  have rules : Dj_move_rules_d k ω := ⟨dj_tail_rules_l Z hw no,dj_restore_l C hw⟩
  exact (dj_move_rules_sat_l l ρ .newest).mp (eq.mpr ((dj_move_rules_sat_l k ξ .newest).mpr rules))

variable (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ) (prep : Dj_prepared_d k ω μ B p)
  (lim : M.IsLimitOrdinal η) (front : Dj_front_d k ω η S) (first : Dj_first_d k ω η S s)
  (et : Rd_entry_d η τ p) (st : Rd_entry_d S T p) (miss : ¬ M.mem s B)
include wm reg prep lim front first et st miss

private theoremₛ Dj_prepared_d.not_all_low_l {D X U α L Q G R H}
    (code : Rd_triple_d s D X U) (sub : M.MemberSubset U X)
    (h : Dj_history_d k D X U α L Q G R H) (wa : M.mem ω α)
    (low : ∀ i, M.mem i ω → ∀ a, Rd_entry_d i a R → M.mem a η) : False := by
  have up := h.diagram.order.ordinal.transitive ω wa
  obtainₛ c,cut := ⟪R ↾ ω⟫ using I
  have seq : Dj_critical_seq_d k ω s c := by
    refine ⟨D,X,U,code,?_⟩
    intro i iw
    obtain_dep ⟨a,Y,V,_,_,tip⟩ := h.at_l (up i iw)
    exact ⟨a,Y,V,h.iterate_l Z tip,(cut.2 i a).mpr ⟨iw,tip.1⟩⟩
  have fn : Fn0_d ω η c := fn0_of_function_l k
    ⟨cut.isSetFunction h.index_function,cut.isDomainOf h.index_domain up,by
      intro i iw
      obtain_dep ⟨a,ia⟩ := (h.index_domain i).mp (up i iw)
      exact ⟨a,low i iw a ia,(cut.2 i a).mpr ⟨iw,ia⟩⟩⟩
  have cb := prep.critical_sequence_l C hw wm reg top lim front first et st seq fn
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  have lw : M.IsLimitOrdinal ω := ⟨hw.isOrdinal k,⟨z,zw⟩,fun i iw =>
    (hw.1.2 i iw).imp fun _ q => ⟨q.2,q.1.predecessor_mem⟩⟩
  obtain_dep ⟨d,Y,V,_,_,tip⟩ := h.at_l wa
  have stage := (h.stages _ _ _ _ _ _ tip).1
  have db : M.mem d B := by
    have eb := top.src_l et
    rcases KP.ordinal_trichotomy_l k stage.ordinal lim.1 with eq | lt | gt
    · exact eq.symm ▸ eb
    · exact top.trans η eb d lt
    obtain_dep ⟨i,a,iw,ia,ea⟩ := (h.index_limit_l Z lw tip.1 η).mp gt
    exact (KP.mem_irrefl_d k η (lim.1.transitive a (low i iw a ia) η ea)).elim
  obtain_dep ⟨_,_,root⟩ := h.root_at_l ⟨ω,wa⟩ zero
  have wd := ordinal_down_l k lw.1 stage.ordinal
    (ra_limit_omega_l Z hw (h.stages _ _ _ _ _ _ root).1.limit_l) (h.index_lt_l Z zw root.1 tip.1)
  obtain_dep ⟨_,level⟩ := h.tail_level_l Z sub lw tip cut
  obtain ⟨tail,restore⟩ := lr_move_rules_l C hw top no read
  let r : N.Domain := ⟨c,cb⟩
  let b : N.Domain := ⟨d,db⟩
  obtain ⟨_,yb,vb⟩ := tail.capture_l Z top.trans top.ne_l l (ξ := o) (c := r) (d := b) wd level stage
  have pos : Dj_mouse_at_d k s ω d Y V := ⟨D,X,U,code,h.iterate_l Z tip⟩
  exact miss (restore.root_l Z top.trans top.ne_l top.native hw first.1 pos yb vb)

/-- 选择最早的一站，此前的全部临界点都仍能作为低序数参数。 -/
theoremₛ Dj_prepared_d.finite_move_l : ∃ n d X U, Dj_moved_d k ω η s n d X U := by
  obtain_dep ⟨D,X,U,code,m⟩ := first.1.mouse_l
  obtain_dep ⟨α,L,Q,G,R,H,step,h⟩ := m.2.1.at_l (hw.isOrdinal k)
  have wa := step.predecessor_mem
  obtainₛ A,readA := ⟪i ∈ ω | ∃ a, rd_entry0_sat_l(i,a,R) ∧ η ⊆ a⟫
  have below {i a} (iw : M.mem i ω) (ia : Rd_entry_d i a R) (out : ¬ M.mem i A) : M.mem a η := by
    obtain_dep ⟨_,_,_,_,tip⟩ := h.at_index_l ia
    have oa := (h.stages _ _ _ _ _ _ tip).1.ordinal
    have no (sub : M.MemberSubset η a) := out ((readA i).mpr ⟨iw,a,ia,sub⟩)
    rcases KP.ordinal_trichotomy_l k oa lim.1 with eq | lt | gt
    · exact (no (eq ▸ fun _ p => p)).elim
    · exact lt
    · exact (no (oa.transitive η gt)).elim
  have ne : ∃ i, M.mem i A := by
    apply Classical.byContradiction
    intro none
    exact prep.not_all_low_l C hw top no read wm reg lim front first et st miss code m.2.2.1 h wa
      fun i iw a ia => below iw ia fun hi => none ⟨i,hi⟩
  obtain_dep ⟨n,na,least⟩ := KP.mem_minimal_exists_d k ne
  obtain_dep ⟨nw,d,nd,high⟩ := (readA n).mp na
  obtain_dep ⟨Y,V,_,_,tip⟩ := h.at_index_l nd
  refine ⟨n,d,Y,V,nw,⟨D,X,U,code,h.iterate_l Z tip⟩,high,?_⟩
  intro i a T W inf pos
  have iw := (hw.isOrdinal k).transitive n nw i inf
  obtain_dep ⟨b,P,F,_,_,here⟩ := h.at_l (h.diagram.order.ordinal.transitive ω wa i iw)
  have station : Dj_mouse_at_d k s i b P F := ⟨D,X,U,code,h.iterate_l Z here⟩
  exact (station.unique_l Z pos).1 ▸ below iw here.1 (fun ia => least i ia inf)

end YesMetaZFC.SetTheory.InnerModel
