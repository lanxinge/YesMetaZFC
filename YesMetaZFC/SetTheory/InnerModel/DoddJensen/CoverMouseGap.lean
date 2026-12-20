import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseOrdinary
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 活动谓词中第一次出现壳外低表

在给定的实际鼠层中同时最小化所有低子集和低二元关系的出现位置。
前驱必须含临界点以下的全部序数，但临界点本身未必是前驱的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s n d X U a W Y : M.Domain}
  {Φ : List Lr_formula}

structure Dj_active_gap_d (η B d X U a W Y : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  level : Ja_value_d U a W
  step : Ja_step_d U W Y
  inside : M.MemberSubset Y X
  tall : M.MemberSubset d W
  old : Dj_readable_d η W B
  new : ∃ v, M.mem v η ∧ ∃ x, M.mem x Y ∧ Ra_bounded_d v x ∧ ¬ M.mem x B

variable (l : M.Models KP) in
private set_predicate Dj_change_at_d / dj_change_at_m (η B U a) in M using l,l.1 :=
  ⟪∃ W Y, Ja_value_d(U,a,W) ∧ ja_step_sat_l(U,W,Y) ∧
    ∃ v ∈ η, ∃ x ∈ Y, Ra_bounded_d(v,x) ∧ x ∉ B⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (st : Dj_stage_d d X U)
include Z hw st

/-- 若前驱的序数高度低于 d，则 V_d 已容纳整个后继。此处的测度迹为空。 -/
theoremₛ Dj_stage_d.pure_step_l {z} (zero : ∀ t, ¬ M.mem t z)
    (oa : M.IsOrdinal a) (lev : Ja_value_d U a W) (step : Ja_step_d U W Y)
    (below : ¬ M.MemberSubset d W) : ∀ x, M.mem x Y → Ja_member_d z x := by
  obtain_dep ⟨ξ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  have ox := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) oa mul
  obtain_dep ⟨H,rh⟩ := ZF.v_exists_l I Z ox
  obtain_dep ⟨V,rv⟩ := ZF.v_exists_l I Z st.ordinal
  have ⟨wh,sub⟩ := ja_rank_bound_l Z hw oa mul lev rh
  have xd : M.mem ξ d := by
    rcases KP.ordinal_trichotomy_l k ox st.ordinal with eq | lt | gt
    · exact (below (eq ▸ sub)).elim
    · exact lt
    · exact (below fun t td => sub _ (ox.transitive d gt t td)).elim
  have wv := (ZF.v_unfold_l I Z rv W).mpr ⟨ξ,H,xd,rh,wh⟩
  have closed : Ra_closed_d U V := ⟨rd_v_limit_closed_l Z st.limit_l rv,
    fun _ h _ cut => v_subset_mem_l I rv h fun _ m => (cut.1 _ m).1⟩
  have yv := ja_step_le_l K (v_transitive_l I rv W wv) wv closed step
  have empty t (ty : M.mem t Y) (tu : M.mem t U) : False := by
    obtain_dep ⟨b,T,bd,rank,low⟩ := (ZF.v_unfold_l I Z rv t).mp (yv t ty)
    obtain_dep ⟨P,pu,tail⟩ := st.tails b bd
    obtain_dep ⟨C,cu,ct,cp⟩ := st.ultra.base.meet t P tu pu
    obtain_dep ⟨i,ic⟩ := st.ultra.proper C cu
    have oi := st.ordinal.mem (st.ultra.base.bounds t tu i (ct i ic))
    have ib := KP.v_ordinal_height_l k rank oi (low _ (ct i ic))
    exact KP.mem_irrefl_d k b ((st.ordinal.mem bd).transitive i ib b (tail i (cp i ic)))
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨T,lt⟩ := ja_value_exists_l K U b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lev lt)
  exact fun x xy => ⟨b,Y,ob,ja_value_congr_l K ob lt fun t ty => iff_of_false (empty t ty) (zero t),xy⟩

/-- 在原鼠层上取最小值，不把迭代高度的可比较性当作前提。 -/
theoremₛ Dj_mouse_hull_d.first_table_l (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ)
    (fail : ¬ Dj_readable_d η X B) : ∃ a W Y, Dj_active_gap_d η B d X U a W Y := by
  obtain_dep ⟨b,ob,lx⟩ := st.level
  have some : ∃ a, M.mem a b ∧ Dj_change_at_d η B U a := by
    apply Classical.byContradiction
    intro none
    apply fail
    intro v ve x xx low
    obtain_dep ⟨a,ab,W,lev,Y,step,xy⟩ := (ja_value_equation_l K lx x).mp xx
    exact Classical.byContradiction fun out => none ⟨a,ab,W,Y,lev,step,v,ve,x,xy,low,out⟩
  obtain_dep ⟨i,ib,atI⟩ := some
  let φ : UnarySchema 3 := ⟨closedₛ dj_change_at_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases η (Fin.cases B (fun _ => U)),fun _ => U⟩
  have read a : φ.denote ρ a ↔ Dj_change_at_d η B U a := readₛ dj_change_at_sat_l k ..
  obtain_dep ⟨a,oa,atA,min⟩ := ZF.ordinal_min_l Z φ ρ (ob.mem ib) ((read i).mpr atI)
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k oa (ob.mem ib) with rfl | lt | gt
    · exact ib
    · exact ob.transitive i ib a lt
    · exact (min i gt ((read i).mpr atI)).elim
  obtain_dep ⟨W,Y,lev,step,new⟩ := (read a).mp atA
  refine ⟨a,W,Y,oa,lev,step,fun x xy => (ja_value_equation_l K lx x).mpr ⟨a,ab,W,lev,Y,step,xy⟩,?_,?_,new⟩
  · apply Classical.byContradiction
    intro below
    obtain_dep ⟨z,L,zero,_,lb,_,_,pure⟩ := g.constructible
    obtain_dep ⟨v,ve,x,xy,low,out⟩ := new
    exact out (g.trans L lb x (pure ve low (st.pure_step_l Z hw zero oa lev step below x xy)))
  · intro v ve x xw low
    obtain_dep ⟨i,ia,T,lt,P,next,xp⟩ := (ja_value_equation_l K lev x).mp xw
    exact Classical.byContradiction fun out => min i ia ((read i).mpr ⟨T,P,lt,next,v,ve,x,xp,low,out⟩)

end

theoremₛ Dj_mouse_hull_d.active_gap_l (C : M.Models ZFC) (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ)
    (g : Dj_mouse_hull_d (ZF.modelsKP (ZFC.models_zf_l C)) ω μ δ κ τ η B j A S s Φ)
    (move : Dj_moved_d (ZF.modelsKP (ZFC.models_zf_l C)) ω η s n d X U) :
    ∃ a W Y, Dj_active_gap_d η B d X U a W Y := by
  let Z := ZFC.models_zf_l C
  have it := (move.station.stage_l Z g.first.1.mouse_l).1
  exact g.first_table_l Z hw (it.stage_l Z) (g.not_readable_l C hw wm reg move)

end YesMetaZFC.SetTheory.InnerModel
