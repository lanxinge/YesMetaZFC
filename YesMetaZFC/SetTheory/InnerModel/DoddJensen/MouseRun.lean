import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP
import YesMetaZFC.SetTheory.Collapse.TransitiveImage

/-! # 传递小模型中的生成与恢复

用同一种生成记录处理两个方向。壳为全载体时记录见证生成性，壳是
比较像时记录连同传递坍塌唯一确定原鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_hull_d / dj_hull_m (ω Y V ρ q H) in M using k, k.1 :=
  ⟪∃ β L T, KP.ord0_sat_l(β) ∧ Ra_order_value_d(V,β,Y,L) ∧
    (∀ x, x ∈ T ↔ x ∈ ρ ∨ esp_eq(x,q)) ∧ T ⊆ H ∧
    Ra_sw_closed_d(ω,V,Y,L,H) ∧ Ra_sw_run_d(ω,V,Y,L,T,H)⟫

variable (k : M.Models KP) in
set_predicate Dj_short_run_d / dj_short_run_m (ω θ s) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ D X U γ ρ p, Rd_triple_d(s,D,X,U) ∧ Dj_stage0_d(D,X,U) ∧ U ⊆ X ∧ ρ ∈ θ ∧
    KP.succ0_sat_l(ρ,γ) ∧ ρ ∈ D ∧ Finite_d(ω,p) ∧ (∀ x ∈ p, KP.ord0_sat_l(x)) ∧
    Dj_hull_d(ω,X,U,ρ,p,X)⟫

variable (k : M.Models KP) in
set_predicate Dj_recover_d / dj_recover_m (ω A b Y V ρ q) in M using k, k.1 :=
  ⟪∃ s ∈ A, ∃ H, Dj_hull_d(ω,Y,V,ρ,q,H) ∧ Dj_result_d(b,V,H,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem Dj_short_d.run_l {ω θ s : M.Domain} (hw : M.IsOmega ω) (h : Dj_short_d k ω θ s) :
    Dj_short_run_d k ω θ s := by
  obtain_dep ⟨D, X, U, γ, ρ, p, code, m, rt, step, rd, fin, op, A, β, L, T, cut, ob, ord, seed, hull⟩ := h
  have eq : A = U := Z.1.eq_of_same_members _ _ fun x =>
    (ra_cut_iff_l.mp cut x).trans ⟨And.right, fun hx => ⟨m.2.2.1 x hx, hx⟩⟩
  subst A
  exact ⟨D, X, U, γ, ρ, p, code, m.1, m.2.2.1, rt, step, rd, fin, op, β, L, T, ob, ord, seed,
    hull.1, hull.2.1, hull.run_l Z hw ob ord⟩

theorem Dj_basis_d.recover_l {ω θ A b Y V γ ρ q : M.Domain} (hw : M.IsOmega ω)
    (h : Dj_basis_d k ω θ A) (it : Dj_iterable_d k b Y V) (sub : M.MemberSubset V Y)
    (gb : M.mem γ b) (step : M.SuccessorOf ρ γ) (rt : M.mem ρ θ) (qy : M.mem q Y)
    (fin : Finite_d I ω q) (ord : ∀ x, M.mem x q → M.IsOrdinal x) :
    Dj_recover_d k ω A b Y V ρ q := by
  obtain_dep ⟨s, ⟨D, X, U, code, m⟩, orig⟩ := Dj_origin_d.exists_l Z hw it sub gb step qy fin ord
  have st := it.stage_l Z
  obtain_dep ⟨a, oa, ly⟩ := st.level
  have sa : M.mem s A ∧ M.MemberSubset ρ Y := by
    obtain_dep ⟨_, _, _, p, _, c, _, _, g, ⟨_, _, _, _, _, _, f⟩, _, _, fix⟩ := orig
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code c
    exact ⟨(h s).mpr ⟨D, X, U, γ, ρ, p, code, m, rt, step, g⟩,
      fun i hi => f.inject.1.output_mem_of_pairMember (fix i hi)⟩
  obtain_dep ⟨T, β, L, H, seed, ob, order, hull⟩ := ra_sw_projectum_hull_l Z oa hw ly sa.2 qy
  exact ⟨s, sa.1, H, ⟨β, L, T, ob, order, seed, hull.1, hull.2.1, hull.run_l Z hw ob order⟩,
    orig.collapse_l Z hw st ob order seed hull⟩

section
variable {B : M.Domain} (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KP)
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
include Z tr l

theorem rt_sw_hull_l {w V Y L T H : N.Domain} (hw : M.IsOmega w.val)
    (th : N.MemberSubset T H) (cl : Ra_sw_closed_d l w V Y L H) (run : Ra_sw_run_d l w V Y L T H) :
    Ra_sw_hull_d k w.val V.val Y.val L.val T.val H.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  exact ⟨fun x hx => th ⟨x, tr T.val T.property x hx⟩ hx, rt_sw_closed_l tr ne l Z hw cl,
    run.minimal_l l Z e ei full (rt_omega_l tr ne Z.1 w hw) hw⟩

omit Z l in
theorem rt_insert_l {ρ q T : N.Domain} (seed : ∀ x, N.mem x T ↔ N.mem x ρ ∨ x = q) :
    ∀ x, M.mem x T.val ↔ M.mem x ρ.val ∨ x = q.val := by
  intro x
  constructor
  · intro hx
    exact ((seed ⟨x, tr T.val T.property x hx⟩).mp hx).imp id (congrArg Subtype.val)
  · rintro (hx | rfl)
    · exact (seed ⟨x, tr ρ.val ρ.property x hx⟩).mpr (.inl hx)
    · exact (seed q).mpr (.inr rfl)

theorem Dj_hull_d.read_l {w Y V ρ q H : N.Domain} (hw : M.IsOmega w.val)
    (h : Dj_hull_d l w Y V ρ q H) :
    ∃ β L T, M.IsOrdinal β ∧ Ra_order_value_d V.val β Y.val L ∧
      (∀ x, M.mem x T ↔ M.mem x ρ.val ∨ x = q.val) ∧ Ra_sw_hull_d k w.val V.val Y.val L T H.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtain_dep ⟨β, L, T, ob, ord, seed, th, cl, run⟩ := h
  have order := ord.image_l e ei full
  have ins := rt_insert_l tr ne (T := T) (ρ := ρ) (q := q) seed
  have hull := rt_sw_hull_l Z tr ne l (w := w) hw th cl run
  exact ⟨β.val, L.val, T.val, (rt_ordinal_iff_l tr ne k β).mp ob, order, ins, hull⟩

theorem rt_dj_result_l {b V H s : N.Domain} (h : Dj_result_d b V H s) :
    Dj_result_d b.val V.val H.val s.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtain_dep ⟨a, X, U, F, ⟨t, xu, at'⟩, tx, fn, onto, rel, ba, read⟩ := h
  have f : Mc_map_d H X F := ⟨fn, onto, rel⟩
  have g := f.image_l l k e ei full
  have xt : M.TransitiveSet X.val := fun i hi j hj =>
    tx ⟨i, tr X.val X.property i hi⟩ hi ⟨j, tr i (tr X.val X.property i hi) j hj⟩ hj
  refine ⟨a.val, X.val, U.val, F.val, ⟨t.val, image_kpair_l e full xu, image_kpair_l e full at'⟩,
    xt, g.function, g.onto, g.member, KP.kp_edge_image_l l k e ei full ba, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨y, hy, yx⟩ := (read ⟨x, tr U.val U.property x hx⟩).mp hx
    exact ⟨y.val, hy, KP.kp_edge_image_l l k e ei full yx⟩
  · rintro ⟨y, hy, yx⟩
    let v : N.Domain := ⟨x, tr X.val X.property x (g.function.bound_l yx).2⟩
    let u : N.Domain := ⟨y, tr V.val V.property y hy⟩
    exact (read v).mpr ⟨u, hy, (rt_entry_l tr ne Z.1 u v F).mpr yx⟩

theorem Dj_recover_d.read_l {w A b Y V ρ q : N.Domain} {s : M.Domain} (hw : M.IsOmega w.val)
    (h : Dj_recover_d l w A b Y V ρ q) (st : Dj_stage_d b.val Y.val V.val)
    (orig : Dj_origin_d k w.val b.val Y.val V.val ρ.val q.val s) : M.mem s A.val := by
  obtain_dep ⟨t, ta, H, gen, res⟩ := h
  obtain_dep ⟨β, L, T, ob, ord, seed, hull⟩ := gen.read_l Z tr ne l hw
  have eq := (rt_dj_result_l Z tr ne l res).unique_l (ZF.models_kpi_l Z)
    (orig.collapse_l Z hw st ob ord seed hull)
  exact eq ▸ (show M.mem t.val A.val from ta)

end
end YesMetaZFC.SetTheory.InnerModel
