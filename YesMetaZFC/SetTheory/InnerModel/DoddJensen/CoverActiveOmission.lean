import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePull

/-! # 在坍塌层的宏后继中重新截出同一遗漏集合

低域可以是序数子集，也可以是低序数上的二元关系。先逐点固定其成员，
再对定义域整体应用低关系的反射，测试参数只需有原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n m l F G F₀ G₀ U₀ Y₀ P₀ : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ detect_l (u : Ra_measured_m k ω r.β U₀ r.R Y₀ P₀) (eq : u.V = r.D)
    (read : Dj_tail_read_d l r.c r.β U₀ Y₀) : M.mem h.mark.x Y₀ := by
  let t := h.mark
  have base := r.span.2.1
  obtain ⟨da,pa⟩ := base.unpair_l Z h.t h.degree r.span.1.2.1 t.pair
  obtain_dep ⟨D,dr,dd⟩ := r.onto.2 t.D da
  obtain_dep ⟨p,pr,pp⟩ := r.onto.2 t.p pa
  have f := (r.map_l Z eq u.model).s0_l I
  have b := u.base_l Z
  have c := h.t.base_l Z
  have low x (xv : M.mem x t.v) := r.fixed x (t.ordinal.transitive _ t.low _ xv)
  have all : D = t.D ∧ ∀ x, M.mem x t.D → Rd_entry_d x x r.e := by
    rcases t.bound with sub | rel
    · exact ⟨f.low_subset_l Z u.model h.t.model b.trans c.trans low (r.fixed _ t.low) dd (.inr sub),
        fun x xd => low x (sub x xd)⟩
    obtainₛ Q,sq := ⟪(t.v) ×ₖ (t.v)⟫
    have sub : M.MemberSubset t.D Q := fun x xd => (sq x).mpr (rel x xd)
    refine ⟨f.low_relation_l Z u.model h.t.model b.trans c.trans low b.closed sq dd sub,?_⟩
    intro x xd
    obtain_dep ⟨_,av,_,bv,tag⟩ := rel x xd
    exact f.low_pair_l Z u.model h.t.model b.trans c.trans low b.closed av bv tag
  obtain_dep ⟨G,ng,comm⟩ := r.pull_l Z u eq read t.program (.inr rfl)
  refine u.subset_l Z ng (all.1 ▸ dr : M.mem t.D r.R) ⟨p,pr,?_⟩
  intro x
  exact (t.read x).trans (and_congr_right fun xd =>
    (r.positive_l Z u eq (h.t.bound_l Z t.program) (u.bound_l Z ng) comm pp (all.2 x xd)).symm)

theoremₛ successor_l (lev : Ja_value_d F r.b r.R) (cut : Ra_cut_d F r.R r.D)
    (meet : ∀ A B, M.mem A F → M.mem B F → ∃ i, M.mem i A ∧ M.mem i B)
    (step : Ja_step_d F r.R Y₀) (read : Dj_tail_read_d l r.c r.β F Y₀) :
    M.mem h.mark.x Y₀ := by
  obtain_dep ⟨_,⟨u⟩⟩ := ra_measured_l Z h.t.omega (r.tall _ (r.omega_l Z)) r.ordinal r.tall meet r.index lev step
  exact r.detect_l Z u (ra_cut_unique_l Z.1 u.cut cut) read

theoremₛ tail_step_l (f : ∀ x, M.mem x F ↔ Dj_eventual_d l r.c r.β x)
    (step : Ja_step_d F r.R Y₀) : M.mem h.mark.x Y₀ := by
  obtain ⟨lev,cut⟩ := (r.level_l Z).trace_l Z f
  have meet A B (af : M.mem A F) (bf : M.mem B F) : ∃ i, M.mem i A ∧ M.mem i B := by
    obtain_dep ⟨_,i,il,tail⟩ := (f A).mp af
    obtain_dep ⟨j,z,jl,ji,jz,zb⟩ := ((f B).mp bf).meet_l Z r.limit.1 il
    obtain_dep ⟨w,wa,jw⟩ := tail j jl ji
    exact ⟨z,(fn0_function_l k r.column).1.2 j w z jw jz ▸ wa,zb⟩
  exact r.successor_l Z lev cut meet step
    ⟨fun _ _ xf => ((f _).mp xf).meet_l Z r.limit.1,fun x _ => (f x).mpr⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
