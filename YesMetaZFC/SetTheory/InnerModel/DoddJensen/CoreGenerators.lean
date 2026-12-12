import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseWellOrder

/-! # 由鼠模型生成的相对构造类

把鼠模型的三元组作为集合参数。相对层级从该编码的传递闭包出发，因而包含
鼠模型的载体和测度迹。所有这些相对类与普通 L 一起构成候选的 Dodd–Jensen 类。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_mouse_construct_d / dj_mouse_construct_m (s x) in M using k :=
  ⟪∃ T, Tc_d(s, T) ∧ Relative.la_sat_l(T, x)⟫

variable (k : M.Models KP) in
set_predicate Dj_constructible_d / dj_constructible_m (ω x) in M using k :=
  ⟪l_sat_l(x) ∨ ∃ s, Dj_mouse_code_d(ω, s) ∧ Dj_mouse_construct_d(s, x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
include Z

theorem dj_mouse_construct_self_l (s : M.Domain) : Dj_mouse_construct_d s s := by
  obtain_dep ⟨T, hT⟩ := ZF.tc_exists_l (kp_pair_l k) Z s
  exact ⟨T, hT, Relative.la_transitive_l T K₀ hT.1 (Relative.la_seed_l T K₀) hT.2.1⟩

theorem Dj_mouse_construct_d.transitive_l {s x y : M.Domain} (hx : Dj_mouse_construct_d s x)
    (hy : M.mem y x) : Dj_mouse_construct_d s y := by
  obtain_dep ⟨T, hT, hx⟩ := hx
  exact ⟨T, hT, Relative.la_transitive_l T K₀ hT.1 hx hy⟩

theorem Dj_mouse_construct_d.coordinates_l {s D X U : M.Domain} (code : Rd_triple_d s D X U) :
    Dj_mouse_construct_d s D ∧ Dj_mouse_construct_d s X ∧ Dj_mouse_construct_d s U := by
  obtain_dep ⟨T, hT⟩ := ZF.tc_exists_l (kp_pair_l k) Z s
  obtain ⟨hD, hX, hU⟩ := rd_triple_mem_l code hT.1 hT.2.1
  have mem {x} (h : M.mem x T) : Dj_mouse_construct_d s x :=
    ⟨T, hT, Relative.la_transitive_l T K₀ hT.1 (Relative.la_seed_l T K₀) h⟩
  exact ⟨mem hD, mem hX, mem hU⟩

theorem Dj_mouse_construct_d.mono_l {s t x : M.Domain} (hs : Dj_mouse_construct_d t s)
    (hx : Dj_mouse_construct_d s x) : Dj_mouse_construct_d t x := by
  obtain_dep ⟨S, hS, h₀⟩ := hs
  obtain_dep ⟨T, hT, h₁⟩ := hx
  exact ⟨S, hS, Relative.la_seed_mono_l Z hS.1 (Relative.la_tc_l Z hS.1 h₀ hT) h₁⟩

theorem dj_mouse_construct_of_l_l {s x : M.Domain} (hx : L_d x) : Dj_mouse_construct_d s x := by
  obtain_dep ⟨T, hT⟩ := ZF.tc_exists_l (kp_pair_l k) Z s
  exact ⟨T, hT, Relative.la_of_l_l Z hT.1 hx⟩

theorem Dj_constructible_d.transitive_l {ω x y : M.Domain} (hx : Dj_constructible_d k ω x)
    (hy : M.mem y x) : Dj_constructible_d k ω y := by
  rcases hx with h | ⟨s, hs, h⟩
  · exact .inl (l_transitive_l K₀ h hy)
  · exact .inr ⟨s, hs, Dj_mouse_construct_d.transitive_l Z h hy⟩

theorem dj_constructible_ordinal_l {ω a : M.Domain} (oa : M.IsOrdinal a) : Dj_constructible_d k ω a :=
  .inl (l_ordinal_l K₀ oa)

end YesMetaZFC.SetTheory.InnerModel
