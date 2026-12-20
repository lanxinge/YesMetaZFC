import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveGeneration

/-! # 原像壳不能同时含有生成长度和坍塌临界列

临界列的并给出 β。含端点时由首个失败站截住层号，不含端点时由
层号不超过序数高度截住。壳内再多算一个宏后继就会包含遗漏集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n l p : M.Domain} {Φ : List Lr_formula}

local_alias "dj_tail_rule" => (⟨1,dj_tail_rules_m .newest,by simp -implicitDefEqProofs⟩ : Lr_formula)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
  (top : Lr_map_d k ω B p Φ) (no : ¬ Im_measurable_d Z) (read : dj_tail_rule ∈ Φ)
local_alias "N" => rt_model_l B top.ne_l
local_alias "o" => (⟨ω,top.omega⟩ : N.Domain)
local_alias "k₀" => (KPi.models_iff_l.mp top.native).1
include r top

private theoremₛ Dj_reduced_m.end_mem_l (cb : M.mem r.c B) : M.mem r.β B := by
  have cl := rt_rd_closed_l top.trans top.ne_l k₀ k
  obtain_dep ⟨H,hb,ran⟩ := cl.exists_l k .range cb cb cb
  apply cl .union H H H hb hb hb r.β
  intro x
  constructor
  · intro xb
    obtain_dep ⟨_,y,_,iy,xy⟩ := r.cofinal_l Z xb
    exact ⟨y,(ran y).mpr ⟨_,iy⟩,xy⟩
  · rintro ⟨y,yh,xy⟩
    obtain_dep ⟨i,iy⟩ := (ran y).mp yh
    exact r.ordinal.transitive _ (r.column.bound_l iy).2 _ xy

include no read

theoremₛ Dj_reduced_m.omitted_l (lb : M.mem l B) : ¬ M.mem r.c B := by
  intro cb
  have hw := h.t.omega
  let ρ : Env N 1 := ⟨fun _ => o,fun _ => o⟩
  let σ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have eq := top.sat_l Z hw read ρ σ (fun _ => top.omega_l Z hw)
  have rules : Dj_tail_rules_d (M := N) o := (dj_tail_rules_sat_l k₀ ρ .newest).mp
    (eq.mpr ((dj_tail_rules_sat_l k σ .newest).mpr (dj_tail_rules_l Z hw no)))
  have bb := r.end_mem_l Z top cb
  let t : N.Domain := ⟨l,lb⟩
  let c : N.Domain := ⟨r.c,cb⟩
  let b : N.Domain := ⟨r.β,bb⟩
  have ib : M.mem r.b B := by
    rcases r.shape_l Z with ⟨st,_⟩ | ⟨ht,_⟩
    · exact (rules.capture_l Z top.trans top.ne_l k₀ (ξ := t) (c := c) (d := b)
        (r.omega_l Z) (r.level_l Z) st).1
    · rcases KP.ordinal_trichotomy_l k r.index r.ordinal with e | lt | gt
      · exact e.symm ▸ bb
      · exact top.trans _ bb _ lt
      · exact (KP.mem_irrefl_d k _ ((ht _).mpr ⟨ja_value_ordinals_l K r.index r.layer _ gt,r.ordinal⟩)).elim
  let a : N.Domain := ⟨r.b,ib⟩
  obtain_dep ⟨s,os,step⟩ := KP.ordinal_successor_l k₀ (rt_ordinal_l top.trans top.ne_l a r.index)
  obtain_dep ⟨H,D,lev⟩ := (rules t c b (rt_ordinal_l top.trans top.ne_l b r.ordinal) (r.omega_l Z)).1 s os
  have next := lev.image_l Z top.trans top.ne_l
  obtain_dep ⟨F,f⟩ := dj_tail_filter_l Z l r.c r.β
  have src := ((r.level_l Z).trace_l Z f).1
  have dst := (next.trace_l Z f).1
  have last := ja_successor_l K r.index ((rt_successor_l top.trans top.ne_l Z.1 s a).mp step) src dst
  exact h.mark.missing (top.trans H.val H.property _ (r.tail_step_l Z f last))

end YesMetaZFC.SetTheory.InnerModel
