import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredLink

/-! # 两个层次上的有限测度程序

低于 n 的运算在整个像 H 上交换，第 n 级只需在指定闭子集 C 上交换。
最小选值的测试来自严格较低的行，因而总能在全域比较候选。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ D X V P Y W Q j n H C E U i m r F G T A B R : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_sync_d / ra_sync_m (j n H C m F G) in M using e :=
  ⟪∀ U, ((m ∈ n ∧ Formula.satisfies_extensionalEq_iff_eq(U,H)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(m,n) ∧ Formula.satisfies_extensionalEq_iff_eq(U,C))) →
    Ra_link_d(j,U,F,G)⟫

structure Ra_measured_map_d (k : M.Models KP) (s : Ra_measured_m k ω θ D X V P)
    (t : Ra_measured_m k ω θ D Y W Q) (j n H C E : M.Domain) : Prop where
  map : Spred_s0map_d (kp_pair_l k) s.c s.R t.c t.R j s.model.1 t.model.1
  image : ∀ y, M.mem y H ↔ ∃ x, Rd_entry_d x y j
  upper : Ra_mclosed_d Y Q n C
  lower : ∀ i, M.mem i n → Ra_mclosed_d Y Q i H
  sub : M.MemberSubset C H
  degree : M.mem n ω
  naturals : M.MemberSubset ω C
  regular : M.IsRegularCardinal (kp_pair_l k) θ
  uncountable : M.mem ω θ
  filter : Oc_club_filter_d θ D
  club : Oc_club_d θ E
  fixed : ∀ i, M.mem i E → Rd_entry_d i i j
  seeds : M.MemberSubset E C
  endpoint : Rd_entry_d θ θ j

theoremₛ Ra_sync_d.full_l (v : Ra_sync_d j n H C m F G) (mn : M.mem m n)
    (ran : ∀ y, M.mem y H ↔ ∃ x, Rd_entry_d x y j) : Ra_comm_d j F G :=
  (v H (.inl ⟨mn,rfl⟩)).full_l (fun x y xy => (ran y).mpr ⟨x,xy⟩)

theoremₛ Ra_comm_d.sync_l (v : Ra_comm_d j F G) : Ra_sync_d j n H C m F G :=
  fun _ _ => v.link_l

namespace Ra_measured_map_d
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {s : Ra_measured_m k ω θ D X V P} {t : Ra_measured_m k ω θ D Y W Q}
  (h : Ra_measured_map_d k s t j n H C E)
include h

theoremₛ scope_l (at' : (M.mem i n ∧ U = H) ∨ (i = n ∧ U = C)) :
    Ra_mclosed_d Y Q i U ∧ (∀ y, M.mem y U → ∃ x, Rd_entry_d x y j) ∧
      M.MemberSubset E U ∧ M.MemberSubset ω U := by
  rcases at' with ⟨low,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h.lower i low,fun _ a => (h.image _).mp a,
      fun x a => h.sub _ (h.seeds x a),fun x a => h.sub _ (h.naturals x a)⟩
  · exact ⟨h.upper,fun _ a => (h.image _).mp (h.sub _ a),h.seeds,h.naturals⟩

theoremₛ eval_l (iw : M.mem i ω) : Ra_sync_d j n H C i s.H t.H := by
  intro U at'
  obtain ⟨cl,ran,_,wu⟩ := h.scope_l Z at'
  have src := s.base_l Z
  have dst := t.base_l Z
  have test := cl.test_l Z t iw
  have flag := h.map.flag_on_l Z t.omega t.old t.layer t.rank t.order s.model t.model
    (cl.skolem_l Z t iw wu) ran s.old s.layer s.rank s.order
    (s.base.zero_l s.zero) (t.base.zero_l t.zero)
  exact h.map.tm_graph_on_l Z s.model t.model src.trans dst.trans dst.closed
    t.base.functions_l.1 cl.2.1 test.2.2 flag s.base.unfold_l.2.1 t.base.unfold_l.2.1

theoremₛ min_l {F' G'} (ri : M.mem r n)
    (rf : Rd_entry_d r F P) (rg : Rd_entry_d r G Q) (same : Ra_sync_d j n H C r F G)
    (ig : Rd_entry_d i G' Q) (left : Ra_mgraph_d X s.L F F') (right : Ra_mgraph_d Y t.L G G') :
    Ra_sync_d j n H C i F' G' := by
  intro U at'
  obtain ⟨cl,ran,_⟩ := h.scope_l Z at'
  have sx := s.base_l Z
  have ty := t.base_l Z
  exact h.map.min_link_l Z s.model t.model sx.trans ty.trans sx.closed cl.2.1 ran
    (s.well_l Z) (t.well_l Z) (fun _ _ _ _ xu yv => h.map.order_l Z s.old s.layer t.old t.layer
      s.rank s.order t.rank t.order s.model t.model xu yv)
    (s.bound_l Z rf) (t.bound_l Z rg) (same.full_l ri h.image) left right (cl.2.2 _ ig)

theoremₛ quant_l {F' G'} (a : Rd_entry_d i F P) (b : Rd_entry_d i G Q) (c : Rd_entry_d i G' Q)
    (v : Ra_sync_d j n H C i F G) (left : Ra_qgraph_d θ D X F F') (right : Ra_qgraph_d θ D Y G G') :
    Ra_sync_d j n H C i F' G' := by
  intro U at'
  obtain ⟨cl,ran,eu,_⟩ := h.scope_l Z at'
  have base := s.base_l Z
  exact h.map.quant_link_l Z s.model t.model base.trans (t.base_l Z).trans base.closed cl.2.1
    (s.bound_l Z a) (t.bound_l Z b) (v U at') t.omega h.uncountable h.regular h.filter h.club
    h.fixed eu ran (cl.2.2 _ c) left right

theoremₛ return_l {F' G'} (a : Rd_entry_d i F P) (b : Rd_entry_d i G Q) (c : Rd_entry_d i G' Q)
    (v : Ra_sync_d j n H C i F G) (left : Ra_rgraph_d θ D X F F') (right : Ra_rgraph_d θ D Y G G') :
    Ra_sync_d j n H C i F' G' := by
  intro U at'
  obtain ⟨cl,ran,eu,_⟩ := h.scope_l Z at'
  have base := s.base_l Z
  exact h.map.return_link_l Z s.model t.model base.trans (t.base_l Z).trans base.closed cl.2.1
    (s.bound_l Z a) (t.bound_l Z b) (v U at') t.omega h.uncountable h.regular h.filter h.club
    h.fixed eu ran (cl.2.2 _ c) h.endpoint left right

theoremₛ coord_l {left} (a : Ra_coord_graph_d left X F) (b : Ra_coord_graph_d left Y G) :
    Ra_sync_d j n H C i F G :=
  fun _ _ => h.map.coord_link_l Z s.model t.model (s.base_l Z).trans (t.base_l Z).trans a b

theoremₛ zip_l {F' G' T'} (a : Rd_entry_d i F P) (b : Rd_entry_d i G P) (c : Rd_entry_d i T P)
    (a' : Rd_entry_d i F' Q) (b' : Rd_entry_d i G' Q) (c' : Rd_entry_d i T' Q)
    (v : Ra_sync_d j n H C i F F') (w : Ra_sync_d j n H C i G G')
    (left : ∀ ⦃x a b p⦄, Rd_entry_d x a F → Rd_entry_d x b G → KPair_d M p a b → Rd_entry_d x p T)
    (right : ∀ ⦃x a b p⦄, Rd_entry_d x a F' → Rd_entry_d x b G' → KPair_d M p a b → Rd_entry_d x p T') :
    Ra_sync_d j n H C i T T' := by
  have sx := s.base_l Z
  have ty := t.base_l Z
  exact fun U q => h.map.zip_link_l Z s.model t.model sx.trans ty.trans sx.closed ty.closed
    (s.bound_l Z a) (s.bound_l Z b) (s.bound_l Z c) (t.bound_l Z a') (t.bound_l Z b') (t.bound_l Z c')
    (v U q) (w U q) left right

theoremₛ comp_l {F' G' T'} (a : Rd_entry_d i F P) (b : Rd_entry_d i G P) (c : Rd_entry_d i T P)
    (a' : Rd_entry_d i F' Q) (b' : Rd_entry_d i G' Q) (c' : Rd_entry_d i T' Q)
    (v : Ra_sync_d j n H C i F F') (w : Ra_sync_d j n H C i G G')
    (left : ∀ ⦃x y z⦄, Rd_entry_d x y F → Rd_entry_d y z G → Rd_entry_d x z T)
    (right : ∀ ⦃x y z⦄, Rd_entry_d x y F' → Rd_entry_d y z G' → Rd_entry_d x z T') :
    Ra_sync_d j n H C i T T' := by
  intro U q
  exact Ra_link_d.comp_l Z (s.bound_l Z a) (s.bound_l Z b) (s.bound_l Z c)
    (t.bound_l Z a') (t.bound_l Z b') (t.bound_l Z c') (v U q) (w U q)
    ((h.scope_l Z q).1.2.2 _ a') left right

end Ra_measured_map_d
end YesMetaZFC.SetTheory.InnerModel
