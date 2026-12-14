import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePick

/-! # 对原逆坍塌作实际限制，区分两种长超幂的入口

不要求共同层对 K 全部子集封闭。保留临界点、每个较小序数、
以及层内有界测试的原始真值；只在 δ 无 K 前驱时才把最早遗漏点认作 κ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ η X U Y B j r A S : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include hw g

theoremₛ Dj_hull_map_d.stage_frame_l (s : Dj_stage_d κ X U)
    (xy : Rd_entry_d X Y j) (res : M.IsRestrictionOf I r j X) :
    Dj_frame_d k κ X δ Y r ∧ ∀ i, M.mem i κ → Rd_entry_d i i r := by
  have m := g.toLr_map_d
  obtain_dep ⟨a,oa,low⟩ := s.level
  have fn : M.IsSetInjectionFromTo I r X Y := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := m.graph
    have rr := fn0_of_function_l k (res.isSetFunctionFromTo map.1.1 (m.trans _ (m.src_l xy)))
    constructor
    · exact fn0_function_l k (rr.retarget_l (fun x y h =>
        (m.mem_l Z hw ((res.2 x y).mp h).2 xy).mp ((res.2 x y).mp h).1))
    · intro x z y xy zy
      exact m.inj_l ((res.2 x y).mp xy).2 ((res.2 z y).mp zy).2
  refine ⟨⟨(res.2 κ δ).mpr ⟨s.index,g.move⟩,fn,(ja_value_closed_l K oa low).1,?_,
    fun _ h => ja_separation_l Z oa low h,
    fun φ ρ => ja_uniform_l Z oa low s.index s.index φ ρ⟩,
    fun i ik => (res.2 i i).mpr ⟨ja_value_trans_l K low κ s.index i ik,g.fixed i ik⟩⟩
  intro n p dp cp u v par
  exact m.delta_l Z hw p cp dp u v (fun i => ((res.2 _ _).mp (par i)).2)

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)

theoremₛ Dj_stage_front_d.at_limit_l {t i d : D.Domain}
    (td : t.val = δ)
    (neg : ¬ ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v)
    (ci : D.IsCardinal J i) (nd : D.IsHartogsNumber J d i)
    (front : Dj_stage_front_d k ω μ δ κ η B j A S X Y i.val d.val)
    (same : ∀ u, M.mem u κ → ∀ q, M.IsCartesianProduct I q u u → ∀ x,
      (M.MemberSubset x u ∨ M.MemberSubset x q) → (M.mem x X ↔ M.mem x A)) :
    i.val = κ ∧ Dj_prior_d k ω κ A := by
  have im := dj_core_inner_l Z ω
  have oi := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ci.1
  obtain ⟨wi,_,ik,_,_,step,_,prior,_⟩ := front
  have eq : i.val = κ := by
    rcases KP.ordinal_trichotomy_l k oi g.limit.1 with e | lt | gt
    · exact e
    · have dt : d = t := Subtype.ext ((step lt).trans td.symm)
      exact (neg ⟨i,⟨ci,ZF.exists_inclusionInjection W J (ci.1.transitive o wi)⟩,dt ▸ nd⟩).elim
    exact (KP.mem_irrefl_d k κ (ik κ gt)).elim
  refine ⟨eq,?_⟩
  intro u uk q sq x cx hx
  exact (same u uk q sq x hx).mp (prior u (eq.symm ▸ uk) q sq x cx hx)

end YesMetaZFC.SetTheory.InnerModel
