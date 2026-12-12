import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRun
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 保留全部短迭代的有限反射

把生成记录、短迭代以及初段上的恢复一起反射。原像的可迭代性另由
真正的逆坍塌图拉回，不能从小模型所见的有界多次迭代直接推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_local_d / dj_local_m (ω θ A t i) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ D X U b Y V, Rd_triple_d(t,D,X,U) ∧ Dj_iterate_d(D,X,U,i,b,Y,V) ∧
    ∀ C P, Dj_initial_d(C,P,Y,V) → b ∈ C → ∀ γ ∈ b, ∀ ρ ∈ θ, KP.succ0_sat_l(ρ,γ) →
    ∀ q ∈ C, Finite_d(ω,q) → (∀ x ∈ q, KP.ord0_sat_l(x)) → Dj_recover_d(ω,A,b,C,P,ρ,q)⟫

variable (k : M.Models KP) in
set_predicate Dj_extract_d / dj_extract_m (ω θ A x) in M using k :=
  ⟪Dj_mouse_construct_d(A,x) ∧
    ∀ t ∈ A, Dj_short_run_d(ω,θ,t) ∧ (∀ i ∈ θ, Dj_local_d(ω,θ,A,t,i))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theorem Dj_basis_d.extract_l {ω θ A x : M.Domain} (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (h : Dj_basis_d k ω θ A) (hx : Dj_mouse_construct_d A x) : Dj_extract_d k ω θ A x := by
  refine ⟨hx, fun t ta => ⟨((h t).mp ta).run_l Z hw, fun i it => ?_⟩⟩
  have mouse := ((h t).mp ta).mouse_l
  obtain_dep ⟨Y, V, D, X, U, b, code, move⟩ := mouse.target_l Z (ot.mem it)
  obtain_dep ⟨_, _, _, c, m⟩ := mouse
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code c
  refine ⟨D, X, U, b, Y, V, code, move, ?_⟩
  intro C P init bc γ gb ρ rt step q qc fin ord
  have small := (move.iterable_l Z m.2.1).initial_l Z init bc
  obtain_dep ⟨_, _, _, _, _, _, _, cut⟩ := init
  exact h.recover_l Z hw small (fun x xp => (cut.1 x xp).1) gb step rt qc fin ord

section
variable {B : M.Domain} (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable (L : N.Models KPi)
local_alias "l" => (KPi.models_iff_l.mp L).1
include Z tr L

/-- 初段的高度不大于原层高度。先在小模型中重作同一层，再取谓词迹。 -/
theorem rt_dj_initial_l {b Y V : N.Domain} {C P : M.Domain}
    (st : Dj_stage_d b Y V) (init : Dj_initial_d C P Y.val V.val) :
    ∃ c p : N.Domain, Dj_initial_d c p Y V ∧ c.val = C ∧ p.val = P := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtain_dep ⟨a, d, oa, od, ad, lc, ly, cut⟩ := init
  obtain_dep ⟨u, ou, lu⟩ := st.level
  have ou' := (rt_ordinal_iff_l tr ne k u).mp ou
  have lu' := lu.image_l e ei full
  have eq : d = u.val := by
    rcases KP.ordinal_trichotomy_l k od ou' with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d k Y.val (ja_value_mem_l K lt ly lu')).elim
    · exact (KP.mem_irrefl_d k Y.val (ja_value_mem_l K gt lu' ly)).elim
  have sub : M.MemberSubset a u.val := eq ▸ ad
  have ab : M.mem a B := by
    rcases KP.ordinal_trichotomy_l k oa ou' with eq | lt | gt
    · exact eq.symm ▸ u.property
    · exact tr u.val u.property a lt
    · exact (KP.mem_irrefl_d k u.val (sub _ gt)).elim
  let v : N.Domain := ⟨a, ab⟩
  obtain_dep ⟨c, h⟩ := ja_value_exists_l L V v
  obtain_dep ⟨p, g⟩ := ra_cut_exists_l l V c
  have lev := h.image_l e ei full
  have ce : c.val = C := ja_value_unique_l K lev lc
  have pc : Ra_cut_d V.val c.val p.val := g.image_l e ei full
  have pe : p.val = P := ra_cut_unique_l Z.1 pc (ce.symm ▸ cut)
  have vo := rt_ordinal_l tr ne v oa
  have vu : N.MemberSubset v u := fun i hi => sub i.val hi
  exact ⟨c, p, ⟨v, u, vo, ou, vu, h, lu, g⟩, ce, pe⟩

theorem Dj_local_d.read_l {w θ A t i : N.Domain} {D X U b Y V C P γ ρ q s : M.Domain}
    (hw : M.IsOmega w.val) (h : Dj_local_d l w θ A t i)
    (code : Rd_triple_d t.val D X U) (m : Dj_iterable_d k D X U)
    (move : Dj_iterate_d k D X U i.val b Y V) (init : Dj_initial_d C P Y V)
    (bc : M.mem b C) (gb : M.mem γ b) (rt : M.mem ρ θ.val) (step : M.SuccessorOf ρ γ)
    (qc : M.mem q C) (fin : Finite_d I w.val q) (ord : ∀ x, M.mem x q → M.IsOrdinal x)
    (orig : Dj_origin_d k w.val b C P ρ q s) : M.mem s A.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtain_dep ⟨d, x, u, a, y, v, ⟨z, xu, dz⟩, it, recov⟩ := h
  have c : Rd_triple_d t.val d.val x.val u.val :=
    ⟨z.val, image_kpair_l e full xu, image_kpair_l e full dz⟩
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l c code
  have pub := it.image_l l k e ei full
  obtain ⟨rfl, rfl, rfl⟩ := pub.unique_l Z move
  obtain_dep ⟨c, p, small, rfl, rfl⟩ := rt_dj_initial_l Z tr ne L it.stage_l init
  let g : N.Domain := ⟨γ, tr a.val a.property γ gb⟩
  let r : N.Domain := ⟨ρ, tr θ.val θ.property ρ rt⟩
  let z' : N.Domain := ⟨q, tr c.val c.property q qc⟩
  have rec' := recov c p small bc g gb r rt ((rt_successor_l tr ne Z.1 r g).mpr step) z' qc
    (rt_finite_set_l tr ne l Z hw (a := z') fin) (fun j hj => rt_ordinal_l tr ne j (ord j.val hj))
  exact rec'.read_l Z tr ne l hw ((move.iterable_l Z m).initial_l Z init bc |>.stage_l Z) orig

end
end YesMetaZFC.SetTheory.InnerModel
