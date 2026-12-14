import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseFront
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFront

/-! # 逆坍塌中最小生成数据的绝对性

同时保留所有候选参数的真实 Skolem 闭包。有限参数本身已在传递载体中，
所以更小的生成见证也会被原像识别。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_hulls_d / dj_hulls_m (ω D X U) in M using k, k.1, (kp_pair_l k) :=
  ⟪∀ ρ ∈ D, ∀ p ∈ X, Finite_d(ω,p) → (∀ i ∈ p, KP.ord0_sat_l(i)) →
    ∃ H, Dj_hull_d(ω,X,U,ρ,p,H) ∧ (Dj_gen1_d(ω,D,X,U,ρ,p) ↔ esp_eq(H,X))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ dj_hull_gen_l {D X U ρ p H a R T}
    (sub : M.MemberSubset U X) (rd : M.mem ρ D) (fin : Finite_d I ω p) (op : ∀ i, M.mem i p → M.IsOrdinal i)
    (oa : M.IsOrdinal a) (ord : Ra_order_value_d U a X R)
    (seed : ∀ x, M.mem x T ↔ M.mem x ρ ∨ x = p) (hull : Ra_sw_hull_d k ω U X R T H) :
    Dj_gen1_d k ω D X U ρ p ↔ H = X := by
  have cut : Ra_cut_d U X U := ⟨fun x hx => ⟨sub x hx, hx⟩, fun _ _ hx => hx⟩
  refine ⟨?_, fun eq => ⟨rd, fin, op, U, a, R, T, cut, oa, ord, seed, eq ▸ hull⟩⟩
  rintro ⟨_, _, _, A, b, L, S, tr, ob, order, add, all⟩
  obtain rfl := ra_cut_unique_l Z.1 cut tr
  obtain rfl := Z.1.eq_of_same_members T S fun x => (seed x).trans (add x).symm
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | lt | gt
  · obtain ⟨_, rfl⟩ := ra_order_value_unique_l K ord order
    exact hull.unique_l k all
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K ob lt ord order)).elim
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K oa gt order ord)).elim

theoremₛ Dj_mouse1_d.hulls_l {D X U} (hw : M.IsOmega ω) (m : Dj_mouse1_d k ω D X U) :
    Dj_hulls_d k ω D X U := by
  intro ρ rd p px fin op
  have st := dj_stage0_iff_l.mp m.1
  obtain_dep ⟨a, oa, ly⟩ := st.level
  have tx := ja_value_trans_l K ly
  obtain_dep ⟨T, b, R, H, seed, ob, ord, hull⟩ := ra_sw_projectum_hull_l Z oa hw ly
    (tx ρ (tx D st.index ρ rd)) px
  exact ⟨H, ⟨b, R, T, ob, ord, seed, hull.1, hull.2.1, hull.run_l Z hw ob ord⟩,
    dj_hull_gen_l Z m.2.2.1 rd fin op ob ord seed hull⟩

variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KP)
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {w D X U : N.Domain} (hw : M.IsOmega w.val) (sub : N.MemberSubset U X)
  (seeds : Dj_hulls_d l w D X U)
include hw tr sub seeds

theoremₛ Dj_hulls_d.gen_l {r p} :
    Dj_gen1_d l w D X U r p ↔ Dj_gen1_d k w.val D.val X.val U.val r.val p.val := by
  have full := rt_model_full_l tr ne
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have read (rd : N.mem r D) (px : N.mem p X) (fin : Finite_d (kp_pair_l l) w p)
      (op : ∀ i, N.mem i p → N.IsOrdinal i) :
      Dj_gen1_d l w D X U r p ↔ Dj_gen1_d k w.val D.val X.val U.val r.val p.val := by
    obtain_dep ⟨H, run, eq⟩ := seeds r rd p px fin op
    obtain_dep ⟨a, R, T, oa, ord, seed, hull⟩ := run.read_l Z tr ne l hw
    obtain_dep ⟨n, nw, f, inj⟩ := fin
    have fin' : Finite_d I w.val p.val := ⟨n.val, nw, f.val, KP.kp_injection_image_l l k e ei full inj⟩
    have op' i (ip : M.mem i p.val) : M.IsOrdinal i := (rt_ordinal_iff_l tr ne k _).mp (op ⟨i, tr p.val p.property i ip⟩ ip)
    exact eq.trans ((show H = X ↔ H.val = X.val from ⟨congrArg e, fun eq => Subtype.ext eq⟩).trans
      (dj_hull_gen_l Z (D := D.val) (ρ := r.val) (X := X.val) (U := U.val) (H := H.val)
        (fun x hx => sub ⟨x, tr U.val U.property x hx⟩ hx) rd fin' op' oa ord seed hull).symm)
  constructor
  · intro g
    exact (read g.1 g.parameter_mem_l g.2.1 g.2.2.1).mp g
  · intro g
    exact (read g.1 g.parameter_mem_l (rt_finite_set_l tr ne l Z hw g.2.1)
      (fun i hi => (rt_ordinal_iff_l tr ne k i).mpr (g.2.2.1 i.val hi))).mpr g

theoremₛ Dj_hulls_d.standard_l {r p} (h : Dj_std1_d l w D X U r p) :
    Dj_std1_d k w.val D.val X.val U.val r.val p.val := by
  have gen {i q : N.Domain} := seeds.gen_l Z tr ne l hw sub (r := i) (p := q)
  refine ⟨gen.mp h.1, ?_, ?_⟩
  · intro i q g
    let a : N.Domain := ⟨i, tr D.val D.property i g.1⟩
    let b : N.Domain := ⟨q, tr X.val X.property q g.parameter_mem_l⟩
    exact (h.2.1 a b (gen.mpr g)).imp (congrArg e) id
  · intro q g
    let b : N.Domain := ⟨q, tr X.val X.property q g.parameter_mem_l⟩
    exact (h.2.2 b (gen.mpr g)).imp (congrArg e)
      (Op_lt_d.image_iff_l (M := N) (N := M) (p := p) (q := b) e (fun _ _ eq => Subtype.ext eq) (rt_model_full_l tr ne)).mpr

end YesMetaZFC.SetTheory.InnerModel
