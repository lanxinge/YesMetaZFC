import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderLog

/-! # 相邻表示的交换图和统一的有界选择
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
set_predicate Dj_record_d / dj_record_m (H i D W p A G F m) in M using e :=
  ⟪∃ r a b c, rd_entry0_sat_l(i,r,H) ∧ Rd_triple_d(r,a,b,c) ∧ Rd_quad_d(a,D,W,p,A) ∧
    Rd_triple_d(c,G,F,m)⟫

/-- 一行的坐标全部由记录决定。 -/
structure Dj_node_m (ω H : M.Domain) where
  i : M.Domain
  iw : M.mem i ω
  D : M.Domain
  W : M.Domain
  p : M.Domain
  A : M.Domain
  G : M.Domain
  F : M.Domain
  m : M.Domain
  code : Dj_record_d H i D W p A G F m

structure Dj_step_d (k : M.Models KP) (κ X U δ Y V j : M.Domain) {ω H : M.Domain}
    (a b : Dj_node_m ω H) : Prop where
  ext : Dj_extension_d k ω κ X U δ Y V j a.A a.G b.D a.F
  main : Dj_principal_d κ δ a.A a.G b.D a.F a.m
  cut : Ra_cut_d V b.D b.W
  comp : ∀ x y z, Rd_entry_d x y a.p → Rd_entry_d y z a.m → Rd_entry_d x z b.p

structure Dj_tower_d (k : M.Models KP) (Λ ω κ L U δ V j X Y H : M.Domain) : Prop where
  omega : M.IsOmega ω
  root : Dj_base_d k κ X U δ Y V j
  limit : M.IsLimitOrdinal κ
  host : Dj_host_d κ Λ
  power : ∀ S, M.MemberSubset S κ → M.mem S Λ → M.mem S X
  square : ∀ {Q}, M.IsCartesianProduct (kp_pair_l k) Q κ κ →
    ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X
  origin : ∀ a, M.mem a U → M.MemberSubset a κ
  target : ∀ a, M.mem a V → M.MemberSubset a δ
  log : Dj_log_d k Λ ω κ L U δ V j H
  step : ∀ a b : Dj_node_m ω H, M.SuccessorOf b.i a.i → Dj_step_d k κ X U δ Y V j a b

namespace Dj_log_d
variable (log : Dj_log_d k Λ ω κ L U δ V j H)
include log

theoremₛ node_l {i} (iw : M.mem i ω) : ∃ a : Dj_node_m ω H, a.i = i := by
  obtain_dep ⟨r, a, b, ir, c, D, W, p, A, _, _, _, _, G, F, m, code, src, _, act, _⟩ := log.row i iw
  exact ⟨⟨i, iw, D, W, p, A, G, F, m, r, a, b, c, ir, code, src, act⟩, rfl⟩

theoremₛ unique_l (a b : Dj_node_m ω H) (e : a.i = b.i) : a = b := by
  cases a with
  | mk i iw D W p A G F m row =>
    cases b with
    | mk l lw T B q E R S n row' =>
      cases e
      obtain_dep ⟨r, x, y, z, ir, cr, src, act⟩ := row
      obtain_dep ⟨s, u, v, w, is', cs, dst, act'⟩ := row'
      obtain rfl := log.single ir is'
      obtain ⟨rfl, _, rfl⟩ := cr.unique_l cs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := src.unique_l dst
      obtain ⟨rfl, rfl, rfl⟩ := act.unique_l act'
      rfl

theoremₛ left_l (a) :
    Dj_present_d k Λ κ L U δ a.D a.W a.p a.A ∧ Dj_pool_d Λ κ a.A a.G := by
  obtain_dep ⟨r, x, _, z, ir, cr, src, act⟩ := a.code
  obtain_dep ⟨s, _, _, is', _, _, _, _, _, _, _, _, _, _, _, _, cs, dst, _, act', pres, _, pool, _⟩ :=
    log.row a.i a.iw
  obtain rfl := log.single ir is'
  obtain ⟨rfl, _, rfl⟩ := cr.unique_l cs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := src.unique_l dst
  obtain ⟨rfl, rfl, rfl⟩ := act.unique_l act'
  exact ⟨pres, pool⟩

theoremₛ right_l (a b) (ab : M.SuccessorOf b.i a.i) :
    Dj_ext_raw_d k κ δ j a.G b.D a.F ∧ Dj_principal_d κ δ a.A a.G b.D a.F a.m ∧ Ra_cut_d V b.D b.W ∧
      ∀ x y z, Rd_entry_d x y a.p → Rd_entry_d y z a.m → Rd_entry_d x z b.p := by
  obtain_dep ⟨r, _, _, _, ir, cr, src, act⟩ := a.code
  obtain_dep ⟨t, _, _, _, lt, ct, end', _⟩ := b.code
  obtain_dep ⟨s, _, _, is', _, _, _, _, _, _, _, _, _, _, _, _, cs, dst, end'', act', _, _, _, rest⟩ :=
    log.row a.i a.iw
  obtain rfl := log.single ir is'
  obtain ⟨rfl, _, rfl⟩ := cr.unique_l cs
  obtain rfl := log.link ab is' lt cs ct
  obtain ⟨rfl, rfl, rfl, rfl⟩ := src.unique_l dst
  obtain ⟨rfl, rfl, rfl, rfl⟩ := end'.unique_l end''
  obtain ⟨rfl, rfl, rfl⟩ := act.unique_l act'
  exact rest

end Dj_log_d

end YesMetaZFC.SetTheory.InnerModel
