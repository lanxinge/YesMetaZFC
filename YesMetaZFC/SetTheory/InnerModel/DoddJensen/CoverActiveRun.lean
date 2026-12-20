import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveWitness
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftLayer

/-! # 临界点列和根图

用同一条真实历史给出全部临界点和根常数。移位可以把第 i 个临界点
送至任意更晚的一个，同时固定所有根常数及前 i 个临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {d X U θ T V i j x y : M.Domain}

structure Dj_high_run_m (k : M.Models KP) (d X U θ T V : M.Domain) where
  α : M.Domain
  L : M.Domain
  Q : M.Domain
  G : M.Domain
  K : M.Domain
  J : M.Domain
  o : M.Domain
  c : M.Domain
  R : M.Domain
  l : M.Domain
  S : M.Domain
  f : M.Domain
  N : M.Domain
  history : Dj_history_d k d X U α L Q G K J
  length : M.SuccessorOf α θ
  empty : ∀ x, ¬ M.mem x o
  root : Dj_at_d Q K J o d X U c R
  tip : Dj_at_d Q K J θ θ T V l S
  leg : It_map_d G o θ f
  column : Fn0_d θ θ N
  res : M.IsRestrictionOf (kp_pair_l k) N K θ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_iterate_d.run_l (run : Dj_iterate_d k d X U θ θ T V) :
    Nonempty (Dj_high_run_m k d X U θ T V) := by
  obtain_dep ⟨α,L,Q,G,K,J,l,S,suc,rec,tip⟩ := run
  have h := (dj_history0_iff_l k).mp rec
  obtainₛ o,zero := ⟪∅[M]⟫
  have ta := suc.predecessor_mem
  have oa := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨θ,ta⟩ zero
  obtain_dep ⟨c,R,root⟩ := h.root_at_l ⟨θ,ta⟩ zero
  obtain_dep ⟨f,leg⟩ := h.map_l oa ta ((h.diagram.order.ordinal.compare_eq_l Z.1 oa ta).imp_right
    (fun t => t.resolve_right (zero θ)))
  obtain_dep ⟨N,fn,res⟩ := h.indices_l Z tip
  exact ⟨α,L,Q,G,K,J,o,c,R,l,S,f,N,h,suc,zero,root,tip,leg,fn,res⟩

namespace Dj_high_run_m
variable (r : Dj_high_run_m k d X U θ T V)
include r

theoremₛ leg_l : Dj_leg_d k d X U θ T V r.f :=
  ⟨r.α,r.L,r.Q,r.G,r.K,r.J,r.o,θ,r.c,r.R,r.l,r.S,(dj_history0_iff_l k).mpr r.history,
    r.empty,r.root,r.tip,r.leg⟩

theoremₛ stage_l : Dj_stage_d θ T V := (r.history.stages _ _ _ _ _ _ r.tip).1

theoremₛ inc_l (ij : M.mem i j) (ix : Rd_entry_d i x r.N) (jy : Rd_entry_d j y r.N) :
    M.mem x y :=
  r.history.index_lt_l Z ij ((r.res.2 _ _).mp ix).2 ((r.res.2 _ _).mp jy).2

theoremₛ cont_l (li : M.IsLimitOrdinal i) (ix : Rd_entry_d i x r.N) (y : M.Domain) :
    M.mem y x ↔ ∃ j z, M.mem j i ∧ Rd_entry_d j z r.N ∧ M.mem y z := by
  obtain ⟨it,ik⟩ := (r.res.2 _ _).mp ix
  refine (r.history.index_limit_l Z li ik y).trans ⟨?_,?_⟩
  · rintro ⟨j,z,ji,jz,yz⟩
    exact ⟨j,z,ji,(r.res.2 _ _).mpr ⟨(r.stage_l Z).ordinal.transitive i it j ji,jz⟩,yz⟩
  · rintro ⟨j,z,ji,jz,yz⟩
    exact ⟨j,z,ji,((r.res.2 _ _).mp jz).2,yz⟩

theoremₛ cofinal_l (xt : M.mem x θ) : ∃ i y, M.mem i θ ∧ Rd_entry_d i y r.N ∧ M.mem x y := by
  obtain_dep ⟨i,y,it,iy,xy⟩ := (r.history.index_limit_l Z (r.stage_l Z).limit_l r.tip.1 x).mp xt
  exact ⟨i,y,it,(r.res.2 _ _).mpr ⟨it,iy⟩,xy⟩

theoremₛ tail_l (xt : M.mem x T) (sub : M.MemberSubset x θ) :
    ∃ i, M.mem i θ ∧ ∀ j z, (i = j ∨ M.mem i j) → Rd_entry_d j z r.N →
      (M.mem x V ↔ M.mem z x) := by
  obtain_dep ⟨i,it,tail⟩ := r.history.limit_measure_tail_l Z (r.stage_l Z).limit_l r.tip xt sub
  exact ⟨i,it,fun j z ij jz =>
    let a := (r.res.2 _ _).mp jz
    tail j z a.1 ij a.2⟩

theoremₛ shift_l (ux : M.MemberSubset U X) (reg : M.IsRegularCardinal I θ)
    (ij : M.mem i j) (ix : Rd_entry_d i x r.N) (jy : Rd_entry_d j y r.N) :
    ∃ g, Dj_base_d k θ T V θ T V g ∧ Rd_entry_d x y g ∧
      (∀ a b, Rd_entry_d a b r.f → Rd_entry_d b b g) ∧
      ∀ l z, M.mem l i → Rd_entry_d l z r.N → Rd_entry_d z z g := by
  obtain_dep ⟨_,_,_,s,_⟩ := ot_gap_reindex_l I Z reg ij (r.column.bound_l jy).1 r.length
  obtainₛ B,ran := ⟪ranₛ(r.f)⟫ via r.history.arrow_function_l r.leg r.root r.tip
  obtain_dep ⟨g,h⟩ := r.history.seed_shift_l Z r.empty r.root r.tip r.leg ux r.length reg r.res ran s
  have sub := (r.history.trace_model_l Z ux r.tip).2.2.1
  exact ⟨g,h.base_l Z (r.stage_l Z) sub,h.2.2.2 _ _ _ _ (s.move_l I) ix jy,
    fun a b ab => h.2.2.1 _ ((ran b).mpr ⟨a,ab⟩),fun l z li lz => h.2.2.2 _ _ _ _ (s.fix_l I li) lz lz⟩

end Dj_high_run_m
end YesMetaZFC.SetTheory.InnerModel
