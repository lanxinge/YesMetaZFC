import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveLift

/-! # 临界点以下代表的截断

把终点函数图中落在旧临界点以下的输出原样保留，其余位置补上任意低值。
截断图的每个成员都在旧临界点的秩段里，因此整图属于较早的真实阶段。
这个阶段上的内部正则性还给出所有保留值的严格上界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {d X U i c A P j b T V W f p v : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_clip_d / dj_clip_m (v c f p) in M using e :=
  ⟪Fn0_d(v,c,p) ∧ ∀ i ∈ v, ∀ y ∈ c, rd_entry0_sat_l(i,y,f) → rd_entry0_sat_l(i,y,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_clip_d.value_l (clip : Dj_clip_d v c f p) {x y} (fn : Fn0_d v W f)
    (xy : Rd_entry_d x y f) (yc : M.mem y c) : Rd_entry_d x y p :=
  clip.2 x (fn.bound_l xy).1 y yc xy

include Z in
theoremₛ dj_clip_graph_l (layer : Ra_level_d V T) (ct : M.mem c T) (ne : ∃ x, M.mem x c)
    (vt : M.mem v T) (ft : M.mem f T) (fn : Fn0_d v W f) :
    ∃ p, M.mem p T ∧ Dj_clip_d v c f p := by
  obtain_dep ⟨a,oa,lev⟩ := layer
  obtain_dep ⟨z,zc⟩ := ne
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp
      (rd_entry0_m (.bound 1) .newest (.bound 4)) (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases c (fun _ => f),fun _ => c⟩
  have sat i x : φ.denote ρ x i ↔ ∀ y, M.mem y c → Rd_entry_d i y f → y = x := by
    simp only [φ,schema_read,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨q,qt,h,read⟩ := ja_uniform_l Z oa lev vt ct φ ρ (Fin.cases ct (fun _ => ft)) (by
    intro i iv
    obtain_dep ⟨x,_,ix⟩ := fn.2.1 i iv
    by_cases xc : M.mem x c
    · exact ⟨x,xc,(sat i x).mpr fun y _ iy => (fn0_function_l k fn).1.2 _ _ _ iy ix⟩
    · exact ⟨z,zc,(sat i z).mpr fun y yc iy =>
        (xc ((fn0_function_l k fn).1.2 _ _ _ iy ix ▸ yc)).elim⟩)
  refine ⟨q,qt,h,?_⟩
  intro i iv y yc iy
  obtain_dep ⟨x,_,ix⟩ := h.2.1 i iv
  exact ((sat i x).mp (read i x ix) y yc iy).symm ▸ ix

/-- 不要求旧阶段是极限站，也不要求代表的原值域有任何层内上界。 -/
theoremₛ Dj_iterate_d.clip_l (early : Dj_iterate_d k d X U i c A P)
    (last : Dj_iterate_d k d X U j b T V) (ij : M.mem i j)
    (vc : M.mem v c) (ft : M.mem f T) (fn : Fn0_d v W f) :
    ∃ p, M.mem p A ∧ Dj_clip_d v c f p := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,h,si,sj,_⟩ := early.arrow_l Z ij last
  have cb := h.index_lt_l Z ij si.1 sj.1
  obtain_dep ⟨_,_,lt⟩ := last.stage_l.level
  have tr := ja_value_trans_l K lt
  have ct := tr b last.stage_l.index c cb
  have lim := early.stage_l.limit_l
  obtain_dep ⟨p,pt,clip⟩ := dj_clip_graph_l Z last.stage_l.level ct lim.2.1 (tr _ ct v vc) ft fn
  obtain_dep ⟨H,vh⟩ := ZF.v_exists_l I Z lim.1
  refine ⟨p,early.later_rank_l Z ij last vh ?_ pt,clip⟩
  intro z zp
  obtain_dep ⟨l,lv,y,yc,pair⟩ := clip.1.1 z zp
  have lc := lim.1.transitive v vc l lv
  exact ZF.v_kpair_mem_l Z lim vh (ZF.v_ordinal_mem_l I Z vh lc) (ZF.v_ordinal_mem_l I Z vh yc) pair

include Z in
theoremₛ Dj_clip_d.bound_l (st : Dj_stage_d c A P) (vc : M.mem v c)
    (pa : M.mem p A) (clip : Dj_clip_d v c f p) (fn : Fn0_d v W f) :
    ∃ u, M.mem u c ∧ ∀ i y, Rd_entry_d i y f → M.mem y c → M.mem y u := by
  obtain_dep ⟨u,uc,read⟩ := st.bounded_l Z vc pa clip.1
  exact ⟨u,uc,fun i y iy yc => read i y (clip.value_l fn iy yc)⟩

end YesMetaZFC.SetTheory.InnerModel
