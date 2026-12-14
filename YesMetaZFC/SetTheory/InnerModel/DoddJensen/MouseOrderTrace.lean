import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyTrace

/-! # 逆坍塌保持鼠模型比较顺序

原像中的比较阶段可以在外部失去正则性。取更大的共同正则阶段，
同步尾迭代保持两个比较三元组的字典序，故排序仍然有效。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω s t : M.Domain}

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

variable {B j : M.Domain} {Φ : List Lr_formula} (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "o" => (⟨ω, h.omega⟩ : N.Domain)
include h

theoremₛ Dj_mouse_lt_d.read_l {a b : N.Domain} (ma : Dj_mouse_code_d k ω a.val)
    (mb : Dj_mouse_code_d k ω b.val)
    (ha : ∀ D X U, Rd_triple_d a D X U → Dj_hulls_d l o D X U)
    (hb : ∀ D X U, Rd_triple_d b D X U → Dj_hulls_d l o D X U)
    (cmp : Dj_mouse_lt_d l o a b) :
    Dj_mouse_lt_d k ω a.val b.val := by
  obtain_dep ⟨θ, F, x, y, st, ax, by', lt⟩ := cmp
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

end YesMetaZFC.SetTheory.InnerModel
