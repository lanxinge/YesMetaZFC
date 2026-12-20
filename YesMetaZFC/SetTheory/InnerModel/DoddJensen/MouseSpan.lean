import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MousePoolTrace

/-! # 将初段的相对构造层送入核心模型
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω θ η S U B j : M.Domain} {Φ : List Lr_formula}

structure Dj_span_d (k : M.Models KP) (ω η S j : M.Domain) : Prop where
  front : Dj_front_d k ω η S
  capture : ∀ {s t}, Rd_entry_d s t j → Dj_short_d k ω η s → M.mem s S
  closed : ∀ {s t}, M.mem t S → Dj_short_d k ω η s → Dj_height_le_d k ω s t → M.mem s S
  layers : ∀ {r a A T Y}, M.mem r η → M.mem a η → Dj_front_d k ω r A → M.MemberSubset A S →
    Tc_d A T → Relative.Ja_value_d T a Y → ∃ W, Rd_entry_d Y W j ∧ Dj_core_d k ω W

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_basis_exists_l (ot : M.IsOrdinal θ) : ∃ U, Dj_basis_d k ω θ U := by
  obtain_dep ⟨δ, H, rank, lim, wd, hh, mem, _⟩ := ZFC.lr_hereditary_l C hw [] θ
  have td := ZF.v_ordinal_height_l Z rank ot mem
  obtainₛ U, sep := ⟪s ∈ H | Dj_short_d(ω, θ, s)⟫
  exact ⟨U, fun s => (sep s).trans ⟨fun g => g.2,
    fun g => ⟨(g.mono_l (lim.1.transitive θ td)).small_l C hw lim wd hh, g⟩⟩⟩

variable (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
include h

theoremₛ dj_span_l (mem : (⟨3, dj_basis_layers_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (core : (⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (basis : Dj_basis_d k ω θ U) (lim : M.IsLimitOrdinal θ)
    (su : Rd_entry_d S U j) (et : Rd_entry_d η θ j) : Dj_span_d k ω η S j := by
  let w : N.Domain := ⟨ω, h.omega⟩
  let b : N.Domain := ⟨η, h.src_l et⟩
  let a : N.Domain := ⟨S, h.src_l su⟩
  let ρ : Env N 3 := ⟨Fin.cases w (Fin.cases b (fun _ => a)), fun _ => w⟩
  let ξ : Env M 3 := ⟨Fin.cases ω (Fin.cases θ (fun _ => U)), fun _ => ω⟩
  have eq := h.sat_l Z hw mem ρ ξ (Fin.cases (h.omega_l Z hw) (Fin.cases et (fun _ => su)))
  have pool : Dj_basis_layers_d l w b a := (dj_basis_layers_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_basis_layers_sat_l k ξ .newest (.bound 1) (.bound 2)).mpr (basis.pool_l C hw lim.1)))
  have le := (h.limit_l Z hw et).mpr lim
  refine ⟨pool.2.1.front_l Z hw h basis le su,?_,
    fun ht hs le' => (pool.2.1.height_l Z hw h basis le su _ ht).2 _ hs le', fun hr ha f sub tc ly =>
    by
      obtain_dep ⟨V,rfl,cv⟩ := pool.recover_l C hw h basis su le hr ha f sub tc ly
      obtain_dep ⟨W,vw⟩ := h.value_l V.property
      exact ⟨W,vw,lr_core_image_l C hw h (V := V) core vw cv⟩⟩
  intro s t st short
  let r : N.Domain := ⟨s,h.src_l st⟩
  exact (pool.1 r).mpr (pool.2.2.1.short_l Z h.trans h.ne_l h.native hw short)

end YesMetaZFC.SetTheory.InnerModel
