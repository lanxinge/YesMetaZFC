import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyTrace

/-! # 逆坍塌保持鼠模型比较顺序

原像中的比较阶段可以在外部失去正则性。取更大的共同正则阶段，
同步尾迭代保持两个比较三元组的字典序，故排序仍然有效。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω s t : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_ranked_d / dj_ranked_m (ω s t) in M using k, k.1 :=
  ⟪Dj_mouse_lt_d(ω,s,t) ∧
    (∀ D X U, Rd_triple_d(s,D,X,U) → Dj_hulls_d(ω,D,X,U)) ∧
    (∀ D X U, Rd_triple_d(t,D,X,U) → Dj_hulls_d(ω,D,X,U))⟫

theoremₛ Dj_mouse_lt_d.asymm_l (Z : M.Models ZF)
    (h : Dj_mouse_lt_d (ZF.modelsKP Z) ω s t) : ¬ Dj_mouse_lt_d (ZF.modelsKP Z) ω t s := by
  obtain_dep ⟨θ, F, x, y, st, a, b, lt⟩ := h
  intro g
  have gt := (dj_mouse_lt_iff_l Z st b a).mp g
  exact Dj_tuple_lt_d.irrefl_l (ZF.modelsKP Z) (Dj_tuple_lt_d.trans_l Z b.tuple_l a.tuple_l lt gt)

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_ranked_iff_l : Dj_ranked_d k ω s t ↔ Dj_mouse_lt_d k ω s t := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain_dep ⟨_, _, _, _, _, ⟨_, _, _, a, m, _⟩, ⟨_, _, _, b, n, _⟩, _⟩ := h
  constructor
  · intro D X U code
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code a
    exact m.hulls_l Z hw
  · intro D X U code
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code b
    exact n.hulls_l Z hw

variable {B j : M.Domain} {Φ : List Lr_formula} (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "o" => (⟨ω, h.omega⟩ : N.Domain)
include h

theoremₛ Dj_ranked_d.read_l {a b : N.Domain} (ma : Dj_mouse_code_d k ω a.val)
    (mb : Dj_mouse_code_d k ω b.val) (cmp : Dj_ranked_d l o a b) :
    Dj_mouse_lt_d k ω a.val b.val := by
  obtain_dep ⟨⟨θ, F, x, y, st, ax, by', lt⟩, ha, hb⟩ := cmp
  have ord := (rt_ordinal_iff_l h.trans h.ne_l k θ).mp st.2.1.isCardinal.1
  have p := ax.read_l Z h.trans h.ne_l l hw ma ha
  have q := by'.read_l Z h.trans h.ne_l l hw mb hb
  obtainₛ S, pair := ⟪{a.val, b.val}⟫
  have fam z (zs : M.mem z S) := ((pair z).mp zs).elim (fun e => e.symm ▸ ma) (fun e => e.symm ▸ mb)
  obtain_dep ⟨κ, P, tk, stage, keys⟩ := dj_family_comparison_l C hw ord fam
  obtain_dep ⟨u, au⟩ := keys _ ((pair _).mpr (.inl rfl))
  obtain_dep ⟨v, bv⟩ := keys _ ((pair _).mpr (.inr rfl))
  exact ⟨κ, P, u, v, stage, au, bv,
    (dj_mouse_key_lt_stable_l Z tk p q au bv).mp (lt.read_l h.trans h.ne_l)⟩

theoremₛ Lr_map_d.mouse_order_l {x y : N.Domain} {a b : M.Domain}
    (mem : (⟨3, dj_ranked_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (xa : Rd_entry_d x.val a j) (yb : Rd_entry_d y.val b j)
    (mx : Dj_mouse_code_d k ω x.val) (my : Dj_mouse_code_d k ω y.val)
    (ma : Dj_mouse_code_d k ω a) (mb : Dj_mouse_code_d k ω b) :
    Dj_ranked_d l o x y ↔ Dj_mouse_lt_d k ω x.val y.val := by
  have pull {r d : N.Domain} {u v} (ru : Rd_entry_d r.val u j) (dv : Rd_entry_d d.val v j)
      (uv : Dj_mouse_lt_d k ω u v) : Dj_ranked_d l o r d := by
    let ρ : Env N 3 := ⟨Fin.cases o (Fin.cases r (fun _ => d)), fun _ => o⟩
    let η : Env M 3 := ⟨Fin.cases ω (Fin.cases u (fun _ => v)), fun _ => ω⟩
    have eq := h.sat_l Z hw mem ρ η (Fin.cases (h.omega_l Z hw) (Fin.cases ru (fun _ => dv)))
    exact (dj_ranked_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
      (eq.mpr ((dj_ranked_sat_l k η .newest (.bound 1) (.bound 2)).mpr ((dj_ranked_iff_l C hw).mpr uv)))
  refine ⟨fun cmp => cmp.read_l C hw h mx my, ?_⟩
  intro st
  rcases dj_mouse_compare_l C hw ma mb with eq | lt | gt
  · have e : x = y := Subtype.ext (h.inj_l (eq ▸ xa) yb)
    subst y
    exact (st.asymm_l Z st).elim
  · exact pull xa yb lt
  · exact (st.asymm_l Z ((pull (r := y) (d := x) yb xa gt).read_l C hw h my mx)).elim

end YesMetaZFC.SetTheory.InnerModel
