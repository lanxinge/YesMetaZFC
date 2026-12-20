import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrderTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseInternal

/-! # 同一生成界内全部初段和相对构造层的反射

对每个初段只需记录它在母集中的标记。将所有标记、生成界和层号一同量化，
故有限反射表的长度与需要重作的相对构造层数无关。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ S : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_basis_layers_d / dj_basis_layers_m (ω θ S) in M using k, k.1 :=
  ⟪Dj_basis_d(ω,θ,S) ∧ Dj_extract_d(ω,θ,S,S) ∧
    Dj_stage_rules_d(ω) ∧
    (∀ s ∈ S, ∀ t ∈ S, esp_eq(s,t) ∨ Dj_mouse_lt_d(ω,s,t) ∨ Dj_mouse_lt_d(ω,t,s)) ∧
    ∀ r ∈ θ, ∀ a ∈ θ, ∀ t, (t ∈ S ∨ esp_eq(t,S)) →
      ∃ A T Y, Dj_cut_d(ω,S,r,t,A) ∧ Tc_d(A,T) ∧ Relative.ja_value_sat_l(T,a,Y) ∧ Dj_core_d(ω,Y)⟫

theoremₛ Dj_basis_d.pool_l (C : M.Models ZFC) (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (h : Dj_basis_d (ZF.modelsKP (ZFC.models_zf_l C)) ω θ S) :
    Dj_basis_layers_d (ZF.modelsKP (ZFC.models_zf_l C)) ω θ S := by
  let Z := ZFC.models_zf_l C
  let K := ZF.models_kpi_l Z
  have fam s hs := ((h s).mp hs).mouse_l
  refine ⟨h, h.extract_l Z hw ot (dj_mouse_construct_self_l Z S), ?_, ?_, ?_⟩
  · exact dj_stage_rules_l Z hw
  · exact fun s hs t ht => dj_mouse_compare_l C hw (fam s hs) (fam t ht)
  · intro r hr a ha t ht
    obtain_dep ⟨A, cut⟩ := dj_cut_exists_l Z ω S r t
    obtain_dep ⟨T, tc⟩ := KPi.tc_exists_l K A
    obtain_dep ⟨Y, ly⟩ := Relative.ja_value_exists_l T K a
    obtain_dep ⟨b, P, slice, base⟩ := cut.core_l C hw (ot.mem hr) (h.front_l.core_l C hw ot) ht fam
    exact ⟨A, T, Y, cut, tc, ly, b, P, slice,
      Dj_mouse_construct_d.mono_l Z base ⟨T, tc, Relative.la_layer_l T K ⟨ot.mem ha, ly⟩⟩⟩

theoremₛ Dj_basis_layers_d.hulls_l {k : M.Models KP} (pool : Dj_basis_layers_d k ω θ S)
    {s} (ss : M.mem s S) (D X U : M.Domain) (code : Rd_triple_d s D X U) : Dj_hulls_d k ω D X U := by
  obtain_dep ⟨_,_,_,tag,m⟩ := ((pool.1 s).mp ss).mouse_l
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l code tag
  exact (pool.2.2.1 D X U m.1 m.2.2.1).1

section
variable {B : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KP)
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {w : N.Domain} (hw : M.IsOmega w.val)
include tr hw

theoremₛ Dj_basis_layers_d.short_l {b S r s} (pool : Dj_basis_layers_d l w b S) (ss : N.mem s S)
    (mouse : Dj_mouse_code_d k w.val s.val) :
    Dj_short_d l w r s ↔ Dj_short_d k w.val r.val s.val := by
  obtain_dep ⟨d, x, u, code, m⟩ := ((pool.1 s).mp ss).mouse_l
  have tag := rt_triple_image_l tr ne code
  have check := pool.hulls_l ss d x u code
  obtain_dep ⟨_, _, _, c, h⟩ := mouse
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tag c
  constructor
  · rintro ⟨_, _, _, γ, ρ, p, co, _, rt, step, gen⟩
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code co
    exact ⟨d.val, x.val, u.val, γ.val, ρ.val, p.val, tag, h, rt, (rt_successor_l tr ne Z.1 ρ γ).mp step,
      (check.gen_l Z tr ne l hw m.2.2.1).mp gen⟩
  · rintro ⟨_, _, _, γ, ρ, p, co, _, rt, step, gen⟩
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tag co
    let i : N.Domain := ⟨ρ, tr r.val r.property ρ rt⟩
    let g : N.Domain := ⟨γ, tr i.val i.property γ step.predecessor_mem⟩
    let q : N.Domain := ⟨p, tr x.val x.property p gen.parameter_mem_l⟩
    exact ⟨d, x, u, g, i, q, code, m, rt, (rt_successor_l tr ne Z.1 i g).mpr step,
      (check.gen_l Z tr ne l hw m.2.2.1 (r := i) (p := q)).mpr gen⟩

end

end YesMetaZFC.SetTheory.InnerModel
