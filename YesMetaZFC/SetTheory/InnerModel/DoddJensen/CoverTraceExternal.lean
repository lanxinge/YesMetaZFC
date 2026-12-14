import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTraceLocal
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # 首迹外逸只可能来自四个外部操作

纤维族的关系参数一定在旧片段以外。若关系已经在内，只需把第二参数
截断到该关系的值域；丢失的空纤维用值域本身作标签补回。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {E x y z t : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (cl : Rd_closed_d E)
include Z cl

theoremₛ dj_fibers_first_l (xe : M.mem x E) (gy : Dj_local_trace_d E y)
    (h : Rd_fun_d .fibers x y z t) : M.mem t E := by
  obtain_dep ⟨R,re,ran⟩ := cl.exists_l k .range xe xe xe
  obtain_dep ⟨B,cut⟩ := ra_cut_exists_l k y R
  have be := gy R re B cut
  by_cases sub : M.MemberSubset y R
  · have eq : B = y := Z.1.eq_of_same_members B y fun i =>
      ⟨fun u => (cut.1 i u).2,fun u => cut.2 i (sub i u) u⟩
    exact cl .fibers x y x xe (eq ▸ be) xe t h
  obtain_dep ⟨u,uy,out⟩ := Classical.byContradiction
    (fun (no : ¬∃ i, M.mem i y ∧ ¬ M.mem i R) =>
      sub fun i iy => Classical.byContradiction fun ir => no ⟨i,iy,ir⟩)
  obtain_dep ⟨B',be',add⟩ := rd_insert_closed_l k cl be re
  have blank a b D (a0 : ¬ M.mem a R) (b0 : ¬ M.mem b R) (ha : Rd_fiber_d x a D) :
      Rd_fiber_d x b D := fun w =>
    ⟨fun wd => (a0 ((ran a).mpr ⟨w,(ha w).mp wd⟩)).elim,
      fun e => (b0 ((ran b).mpr ⟨w,e⟩)).elim⟩
  refine cl .fibers x B' x xe be' xe t fun D => (h D).trans ?_
  constructor
  · rintro ⟨a,ay,q⟩
    by_cases ar : M.mem a R
    · exact ⟨a,(add a).mpr (.inl (cut.2 a ar ay)),q⟩
    exact ⟨R,(add R).mpr (.inr rfl),blank a R D ar (KP.mem_irrefl_d k R) q⟩
  rintro ⟨a,ab,q⟩
  rcases (add a).mp ab with h' | rfl
  · exact ⟨a,(cut.1 _ h').2,q⟩
  exact ⟨u,uy,blank _ u D (KP.mem_irrefl_d k _) out q⟩

theoremₛ dj_trace_fiber_l (gx : Dj_local_trace_d E x) (ye : M.mem y E)
    (h : Rd_fun_d .fiber x y z t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨B,be,add⟩ := rd_insert_closed_l k cl de ye
  obtain_dep ⟨X,xe,read⟩ := gx.square_l Z cl be
  exact ⟨X,y,X,xe,ye,xe,fun w wd =>
    read w y ((add w).mpr (.inl wd)) ((add y).mpr (.inr rfl))⟩

variable (tr : M.TransitiveSet E)
  (room : ∀ D, M.mem D E → ∃ W, M.mem W E ∧ M.TransitiveSet W ∧ M.mem D W)
include tr room

theoremₛ dj_trace_external_l {r : Rd_sym} (gx : Dj_local_trace_d E x)
    (gy : Dj_local_trace_d E y) (h : Rd_fun_d r x y z t) (fail : ¬ Dj_local_trace_d E t) :
    ¬ M.mem x E ∧ (r = .union ∨ r = .range ∨ r = .fibers ∨ (r = .fiber ∧ ¬ M.mem y E)) := by
  have outside (te : M.mem t E) := fail fun _ de _ cut => dj_closed_cut_l Z cl te de cut
  cases r with
  | pair => exact (fail (dj_trace_pair_l cl tr (a := x) (b := y) h)).elim
  | diff => exact (fail (dj_trace_diff_l Z cl gx gy h)).elim
  | prod => exact (fail (dj_trace_prod_l Z cl room gx gy h)).elim
  | mid => exact (fail (dj_trace_mid_l Z cl room gx gy h)).elim
  | last => exact (fail (dj_trace_last_l Z cl room gx gy h)).elim
  | union => exact ⟨fun xe => outside (cl .union x x x xe xe xe t h),.inl rfl⟩
  | range => exact ⟨fun xe => outside (cl .range x x x xe xe xe t h),.inr (.inl rfl)⟩
  | mem => exact (fail (dj_trace_mem_l Z cl room gx h)).elim
  | fibers => exact ⟨fun xe => outside (dj_fibers_first_l Z cl xe gy h),.inr (.inr (.inl rfl))⟩
  | opair =>
    obtain_dep ⟨p,hp⟩ := I.total x y
    have eq := rd_fun_unique_l Z.1 (rd_opair_value_l Z.1 hp) h
    exact (fail (eq ▸ dj_trace_opair_l cl tr hp)).elim
  | triple =>
    obtain_dep ⟨q,hq⟩ := I.total y z
    obtain_dep ⟨p,hp⟩ := I.total x q
    have eq := rd_fun_unique_l Z.1 (rd_triple_value_l Z.1 ⟨q,hq,hp⟩) h
    exact (fail (eq ▸ dj_trace_opair_l cl tr hp)).elim
  | adj =>
    obtain_dep ⟨q,hq⟩ := I.total y z
    obtain_dep ⟨p,hp⟩ := KP.exists_pair k x q
    have eq := rd_fun_unique_l Z.1 (rd_adj_value_l Z.1 hq hp) h
    exact (fail (eq ▸ dj_trace_pair_l cl tr hp)).elim
  | fiber =>
    have ny : ¬ M.mem y E := fun ye => fail (dj_trace_fiber_l Z cl gx ye h)
    refine ⟨fun xe => outside (cl .diff x x x xe xe xe t ?_),.inr (.inr (.inr ⟨rfl,ny⟩))⟩
    exact fun w => ⟨fun wt => (ny (rd_entry_transitive_l tr xe ((h w).mp wt)).2).elim,
      fun u => (u.2 u.1).elim⟩

end YesMetaZFC.SetTheory.InnerModel
