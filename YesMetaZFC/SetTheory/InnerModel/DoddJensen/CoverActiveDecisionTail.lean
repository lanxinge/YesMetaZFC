import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveReduced

/-! # 坍塌列的尾段判定

每个参数在一个较早的壳中已出现。此后每个临界点都可以作为这个壳的新点，
故任意极限长度上的测度迹由整条坍塌列最终落入哪些集合决定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i j l x y z w c β A F : M.Domain}

/-- 第一条只要求与每个尾段相交。反方向只对给定载体中的集合要求。 -/
structure Dj_tail_read_d (l c β F A : M.Domain) : Prop where
  meet : ∀ ⦃x i⦄, M.mem x F → M.mem i l →
    ∃ j y, M.mem j l ∧ ¬ M.mem j i ∧ Rd_entry_d j y c ∧ M.mem y x
  accept : ∀ ⦃x⦄, M.mem x A → Dj_eventual_d l c β x → M.mem x F

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Dj_eventual_d.meet_l (ol : M.IsOrdinal l) (e : Dj_eventual_d l c β x) (il : M.mem i l) :
    ∃ j y, M.mem j l ∧ ¬ M.mem j i ∧ Rd_entry_d j y c ∧ M.mem y x := by
  obtain_dep ⟨_,m,ml,tail⟩ := e
  have later : ∃ j, M.mem j l ∧ ¬ M.mem j i ∧ ¬ M.mem j m := by
    rcases ol.compare_eq_l Z.1 il ml with rfl | lt | gt
    · exact ⟨i,il,KP.mem_irrefl_d k i,KP.mem_irrefl_d k i⟩
    · exact ⟨m,ml,fun mi => KP.mem_irrefl_d k m ((ol.mem ml).transitive i lt m mi),KP.mem_irrefl_d k m⟩
    · exact ⟨i,il,KP.mem_irrefl_d k i,fun im => KP.mem_irrefl_d k i ((ol.mem il).transitive m gt i im)⟩
  obtain_dep ⟨j,jl,ji,jm⟩ := later
  obtain_dep ⟨y,yx,jy⟩ := tail j jl jm
  exact ⟨j,y,jl,ji,jy,yx⟩

namespace Dj_reduced_m
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ sub_l : M.MemberSubset r.D r.R := by
  obtain_dep ⟨_,_,_,_,src,_,_⟩ := r.embedding
  exact src.2.1

theoremₛ subset_l (xy : Rd_entry_d x y r.e) : M.MemberSubset x r.β ↔ M.MemberSubset y θ := by
  rcases r.shape_l Z with ⟨_,edge⟩ | ⟨left,right⟩
  · transferₛ via (r.delta_l Z).delta using [xy,edge] reading Formula.satisfies_subset_iff
  · refine ⟨fun sub => ?_,fun sub w wx => ?_⟩
    · let φ := Formula.forallMem (.newest : Term 1) (KP.ord0_m .newest)
      let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
      have read x : Formula.satisfies (ρ x) φ ↔ ∀ w, M.mem w x → M.IsOrdinal w := by
        simp only [φ,Formula.satisfies_forallMem_iff,KP.ord0_sat_l k]
        rfl
      have ord := (read y).mp (((r.delta_l Z).delta (φ := φ) (.forallMem _ (KP.ord0_delta_l _))
        (by simp [φ]; exact KP.ord0_m_freeClosed _ rfl) (ρ x) (ρ y) (fun _ => xy)).mp ((read x).mpr fun w wx => ((left w).mp (sub w wx)).2))
      exact fun w wy => (right w).mpr ⟨(h.t.base_l Z).trans _ ((r.delta_l Z).inject.1.output_mem_of_pairMember xy)
        w wy,ord w wy⟩
    · obtain_dep ⟨u,_,wu⟩ := r.onto.1.1.2.2 w (r.trans_l Z x (r.onto.1.1.input_mem_of_pairMember xy) w wx)
      exact (r.cut wu).mpr (sub u ((r.mem_l Z wu xy).mp wx))

theoremₛ late_l (ya : M.mem y r.A) :
    ∃ i, M.mem i l ∧ ∀ j, M.mem j l → ¬ M.mem j i →
      ∃ A, Ra_mspan_d W P n h.s h.q h.r.N j A ∧ M.mem y A := by
  obtain_dep ⟨i,C,il,a,yc⟩ := r.span.earlier_l Z h.t r.limit ya
  refine ⟨i,il,?_⟩
  intro j jl ji
  obtain_dep ⟨A,b⟩ := h.span_l Z j
  have sub := (r.limit.1.compare_eq_l Z.1 il jl).elim
    (fun e => show M.MemberSubset i j from e ▸ (fun _ h => h))
    (fun t => (r.limit.1.mem jl).transitive _ (t.resolve_right ji))
  exact ⟨A,b,a.mono_l b sub y yc⟩

theoremₛ decision_l (xr : M.mem x r.R) (xb : M.MemberSubset x r.β) :
    ∃ i, M.mem i l ∧ ∀ j z, M.mem j l → ¬ M.mem j i → Rd_entry_d j z r.c →
      (M.mem z x ↔ M.mem x r.D) := by
  obtain_dep ⟨y,ya,xy⟩ := r.onto.1.1.2.2 x xr
  obtain_dep ⟨i,il,tail⟩ := r.late_l Z ya
  refine ⟨i,il,?_⟩
  intro j z jl ji jz
  obtain_dep ⟨A,a,yh⟩ := tail j jl ji
  obtain_dep ⟨w,jw,zw⟩ := r.original_l Z jz
  exact (r.mem_l Z zw xy).trans
    ((h.member_l Z a jw yh ((r.subset_l Z xy).mp xb)).symm.trans (r.pred_l Z xy).symm)

theoremₛ bounds_l (xd : M.mem x r.D) : M.MemberSubset x r.β := by
  obtain_dep ⟨y,_,xy⟩ := r.onto.1.1.2.2 x (r.sub_l Z x xd)
  exact (r.subset_l Z xy).mpr ((h.r.stage_l Z).ultra.base.bounds y ((r.pred_l Z xy).mp xd))

theoremₛ level_l : Dj_tail_level_d l r.c r.β r.b r.R r.D := by
  refine ⟨r.index,r.layer,r.sub_l Z,?_⟩
  intro x xr
  constructor
  · intro xd
    have sub := r.bounds_l Z xd
    obtain_dep ⟨i,il,tail⟩ := r.decision_l Z xr sub
    refine ⟨sub,i,il,fun j jl ji => ?_⟩
    obtain_dep ⟨z,_,jz⟩ := r.column.2.1 j jl
    exact ⟨z,(tail j z jl ji jz).mpr xd,jz⟩
  · intro e
    obtain_dep ⟨i,il,tail⟩ := r.decision_l Z xr e.1
    obtain_dep ⟨j,z,jl,ji,jz,zx⟩ := e.meet_l Z r.limit.1 il
    exact (tail j z jl ji jz).mp zx

end Dj_reduced_m
end YesMetaZFC.SetTheory.InnerModel
