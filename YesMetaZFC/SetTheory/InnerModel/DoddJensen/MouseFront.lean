import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseReflect

/-! # 小模型中完整参数的坍塌是鼠模型良序的初段

已进入初段的任意一只鼠模型都能在原像中作短迭代。于是生成界仍小的
每一只较早鼠模型均能由原像里的初段、有限参数和坍塌图恢复。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω θ A x B j : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_front_d / dj_front_m (ω θ A) in M using k :=
  ⟪∀ t ∈ A, Dj_short_d(ω,θ,t) ∧
    (∀ s, Dj_short_d(ω,θ,s) → Dj_mouse_lt_d(ω,s,t) → s ∈ A)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {Φ : List Lr_formula} (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
include hw h

theoremₛ Dj_extract_d.height_l {a r u : N.Domain}
    (basis : Dj_basis_d k ω θ A) (lim : M.IsLimitOrdinal r.val)
    (aj : Rd_entry_d a.val A j) (ex : Dj_extract_d l ⟨ω, h.omega⟩ r a u) :
    ∀ t, M.mem t a.val → Dj_short_d k ω r.val t ∧
      ∀ s, Dj_short_d k ω r.val s → Dj_height_le_d k ω s t → M.mem s a.val := by
  intro t ta
  let v : N.Domain := ⟨t, h.trans a.val a.property t ta⟩
  obtain ⟨run, moves⟩ := ex.2 v ta
  obtain_dep ⟨w, tw⟩ := h.value_l v.property
  have big := ((basis w).mp ((h.mem_l Z hw tw aj).mp ta)).mouse_l
  have small := run.read_l Z hw h tw big
  refine ⟨small, ?_⟩
  intro s short lt
  obtain_dep ⟨D, X, U, γ, ρ, p, code, _, rt, step, gen⟩ := short
  obtain_dep ⟨E, Y, V, i, b, W, R, C, P, q, tc, ir, move, init, bc, gb, qc, fin, ord, orig⟩ :=
    lt.local_l Z hw code gen step lim rt
  obtain_dep ⟨_, _, _, c, m⟩ := small.mouse_l
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tc c
  let i' : N.Domain := ⟨i, h.trans r.val r.property i ir⟩
  exact (moves i' ir).read_l Z h.trans h.ne_l h.native hw tc m.2.1 move init bc gb rt step qc fin ord orig

theoremₛ Dj_extract_d.front_l ..
    (basis lim aj ex) :
    Dj_front_d k ω r.val a.val := by
  intro t ht
  obtain ⟨small, sub⟩ := ex.height_l Z hw h basis lim aj t ht
  exact ⟨small, fun s hs lt => sub s hs lt.height_l⟩

omit hw in
theoremₛ rt_dj_construct_l {a u : N.Domain} (hc : Dj_mouse_construct_d a u) :
    ∃ T α Y, Tc_d a.val T ∧ M.IsOrdinal α ∧ Relative.Ja_value_d T α Y ∧ M.mem u.val Y ∧
      M.mem T B ∧ M.mem α B ∧ M.mem Y B := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l h.trans h.ne_l
  obtain_dep ⟨T, tc, α, Y, ⟨oa, ly⟩, uy⟩ := hc
  have out := tc.image_l h.native K e ei full
  have lv := Relative.ja_value_image_l e ei full ly
  exact ⟨T.val, α.val, Y.val, out, (rt_ordinal_iff_l h.trans h.ne_l k α).mp oa,
    lv, uy, T.property, α.property, Y.property⟩

theoremₛ dj_extract_reflect_l {a r u : N.Domain}
    (aj) (rj : Rd_entry_d r.val θ j) (uj : Rd_entry_d u.val x j)
    (mem : (⟨4, dj_extract_m .newest (.bound 1) (.bound 2) (.bound 3),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (ex : Dj_extract_d k ω θ A x) : Dj_extract_d l ⟨ω, h.omega⟩ r a u := by
  let w : N.Domain := ⟨ω, h.omega⟩
  let ρ : Env N 4 := ⟨Fin.cases w (Fin.cases r (Fin.cases a (fun _ => u))), fun _ => w⟩
  let η : Env M 4 := ⟨Fin.cases ω (Fin.cases θ (Fin.cases A (fun _ => x))), fun _ => ω⟩
  have reflect := h.sat_l Z hw mem ρ η (Fin.cases (h.omega_l Z hw)
    (Fin.cases rj (Fin.cases aj (fun _ => uj))))
  exact (dj_extract_sat_l l ρ .newest (.bound 1) (.bound 2) (.bound 3)).mp
    (reflect.mpr ((dj_extract_sat_l k η .newest (.bound 1) (.bound 2) (.bound 3)).mpr ex))

end YesMetaZFC.SetTheory.InnerModel
