import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseSpan

/-! # 首只遗漏短鼠在第二次逆坍塌下保持

把同一生成界下的完整基族也放进第二壳。其原像在真实鼠序中向下封闭，
所以任何比压下来的候选更早的短鼠都已在原像中，能够逐对比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η θ S T P Q s t A σ : M.Domain} {Φ : List Lr_formula}

variable (k : M.Models KP) in
/-- 在生成界 d 下，t 是第一个没有进入 S 的鼠模型。 -/
set_predicate Dj_first_d / dj_first_m (ω d S t) in M using k :=
  ⟪Dj_short_d(ω,d,t) ∧ t ∉ S ∧ (∀ s ∈ S, Dj_mouse_lt_d(ω,s,t)) ∧
    ∀ s, Dj_short_d(ω,d,s) → Dj_mouse_lt_d(ω,s,t) → s ∈ S⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_first_d.unique_l (a : Dj_first_d k ω η S s) (b : Dj_first_d k ω η S t) : s = t := by
  rcases dj_mouse_compare_l C hw a.1.mouse_l b.1.mouse_l with eq | lt | gt
  · exact eq
  · exact (a.2.1 (b.2.2.2 s a.1 lt)).elim
  · exact (b.2.1 (a.2.2.2 t b.1 gt)).elim

variable (h : Lr_map_d k ω A σ Φ)
local_alias "N" => rt_model_l A h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "o" => (⟨ω,h.omega⟩ : N.Domain)
include h

/-- 较早壳只须知道生成界与已有的初段。完整基族只在第二次坍塌中使用。 -/
theoremₛ Dj_first_d.pull_l
    (layers : (⟨3,dj_basis_layers_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (read : (⟨4,dj_first_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (lim : M.IsLimitOrdinal θ) (basis : Dj_basis_d k ω θ Q) (sub : M.MemberSubset T Q)
    (et : Rd_entry_d η θ σ) (pq : Rd_entry_d P Q σ) (mv : Rd_entry_d S T σ)
    (st : Rd_entry_d s t σ) (first : Dj_first_d k ω θ T t) : Dj_first_d k ω η S s := by
  let b : N.Domain := ⟨η,h.src_l et⟩
  let p : N.Domain := ⟨P,h.src_l pq⟩
  let u : N.Domain := ⟨S,h.src_l mv⟩
  let r : N.Domain := ⟨s,h.src_l st⟩
  have pool : Dj_basis_layers_d l o b p := by
    let ρ : Env N 3 := ⟨Fin.cases o (Fin.cases b (fun _ => p)),fun _ => o⟩
    let ξ : Env M 3 := ⟨Fin.cases ω (Fin.cases θ (fun _ => Q)),fun _ => ω⟩
    have eq := h.sat_l Z hw layers ρ ξ (Fin.cases (h.omega_l Z hw) (Fin.cases et (fun _ => pq)))
    exact (dj_basis_layers_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
      (eq.mpr ((dj_basis_layers_sat_l k ξ .newest (.bound 1) (.bound 2)).mpr (basis.pool_l C hw lim.1)))
  have localFirst : Dj_first_d l o b u r := by
    let ρ : Env N 4 := ⟨Fin.cases o (Fin.cases b (Fin.cases u (fun _ => r))),fun _ => o⟩
    let ξ : Env M 4 := ⟨Fin.cases ω (Fin.cases θ (Fin.cases T (fun _ => t))),fun _ => ω⟩
    have eq := h.sat_l Z hw read ρ ξ
      (Fin.cases (h.omega_l Z hw) (Fin.cases et (Fin.cases mv (fun _ => st))))
    exact (dj_first_sat_l l ρ .newest (.bound 1) (.bound 2) (.bound 3)).mp
      (eq.mpr ((dj_first_sat_l k ξ .newest (.bound 1) (.bound 2) (.bound 3)).mpr first))
  have le := (h.limit_l Z hw et).mpr lim
  have front := pool.2.1.front_l Z hw h basis le pq
  have rp : N.mem r p := (pool.1 r).mpr localFirst.1
  refine ⟨(front s rp).1,localFirst.2.1,?_,?_⟩
  · intro x xs
    let a : N.Domain := ⟨x,h.trans S u.property x xs⟩
    obtain_dep ⟨y,xy⟩ := h.value_l a.property
    have ap : N.mem a p := (h.mem_l Z hw xy pq).mpr (sub y ((h.mem_l Z hw xy mv).mp xs))
    exact (pool.order_l C hw h basis pq le ap rp).mp (localFirst.2.2.1 a xs)
  · intro x short lt
    have xp := (front s rp).2 x short lt
    let a : N.Domain := ⟨x,h.trans P p.property x xp⟩
    exact localFirst.2.2.2 a ((pool.1 a).mp xp)
      ((pool.order_l C hw h basis pq le (t := a) xp rp).mpr lt)

end YesMetaZFC.SetTheory.InnerModel
