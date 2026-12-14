import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveNormal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComplete

/-! # 短值域内的测度交及真像基

若一个目标元素落在某旧短列的值域之像内，则当它为正时，已在一枚
真正的旧正集之像以上。这里不假定整张测度是载体元素，也不要求
收集外部选出的可数列到旧载体。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_fill_short_d / dj_fill_short_m (P F i y) in M using e :=
  ⟪(∃ x ∈ P, rd_entry0_sat_l(i,x,F)) → rd_entry0_sat_l(i,y,F)⟫

private set_predicate Dj_meet_below_d / dj_meet_below_m (P B) in M :=
  ⟪∀ x ∈ P, ∀ y ∈ B, y ∈ x⟫

include Z in
theoremₛ Dj_stage_d.short_trace_l {S P F} (src : Dj_stage_d δ H W)
    (kd : M.mem κ δ) (sh : M.mem S H) (fh : M.mem F H) (fn : Fn0_d κ S F)
    (onto : ∀ x, M.mem x S → ∃ i, M.mem i κ ∧ Rd_entry_d i x F) (trace : Ra_cut_d W S P) :
    ∃ B, M.mem B H ∧ M.mem B W ∧ ∀ x, M.mem x P → M.MemberSubset B x := by
  classical
  by_cases ne : ∃ x, M.mem x P
  · obtain_dep ⟨a,oa,lh⟩ := src.level
    have kh := ja_value_trans_l K lh δ src.index κ kd
    have ph := (ja_value_closed_l K oa lh).2 S sh P trace
    let φ : Delta0BinarySchema 2 := {
      code := closedₛ dj_fill_short_m (.bound 2) (.bound 3) .newest (.bound 1)
      delta0 := deltaₛ .imp (.existsMem _ (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..) }
    let ρ : Env M 2 := ⟨Fin.cases P (fun _ => F),fun _ => P⟩
    have read y i : φ.toBinarySchema.denote ρ y i ↔ Dj_fill_short_d P F i y := by
      simp only [φ,schema_read,dj_fill_short_sat_l Z.1]
      rfl
    obtain_dep ⟨G,gh,fg,val⟩ := ja_uniform_l Z oa lh kh ph φ ρ (Fin.cases ph (fun _ => fh)) (by
      intro i _
      by_cases hit : ∃ x, M.mem x P ∧ Rd_entry_d i x F
      · obtain_dep ⟨x,xp,ix⟩ := hit
        exact ⟨x,xp,(read x i).mpr fun _ => ix⟩
      obtain_dep ⟨x,xp⟩ := ne
      exact ⟨x,xp,(read x i).mpr fun h => (hit h).elim⟩)
    obtain_dep ⟨B,bh,bw,cut⟩ := src.complete_l Z ph (fun _ h => (trace.1 _ h).2) kd gh fg
    refine ⟨B,bh,bw,?_⟩
    intro x xp y yb
    obtain_dep ⟨i,ik,ix⟩ := onto x (trace.1 x xp).1
    obtain_dep ⟨t,tp,it⟩ := fg.2.1 i ik
    have eq := (fn0_function_l k fn).1.2 i t x ((read t i).mp (val i t it) ⟨x,xp,ix⟩) ix
    exact eq ▸ ((cut y).mp yb).2 i ik t tp it
  exact ⟨δ,src.index,src.ultra.base.top,fun x h => (ne ⟨x,h⟩).elim⟩

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m) (src : Dj_stage_d δ H W)
  (f : Ra_fin_map_d k H W T V m) (vt : M.MemberSubset V T) (kd : M.mem κ δ)
  (range : ∀ t, M.mem t T → ∃ S S' F, M.mem S H ∧ M.mem F H ∧ Fn0_d κ S F ∧
    (∀ x, M.mem x S → ∃ i, M.mem i κ ∧ Rd_entry_d i x F) ∧ Rd_entry_d S S' m ∧ M.mem t S')
include s src f vt kd range

theoremₛ move_base_l (t : M.Domain) (tv : M.mem t V) :
    ∃ B B', M.mem B W ∧ Rd_entry_d B B' m ∧ M.MemberSubset B' t := by
  obtain_dep ⟨S,S',F,sh,fh,fn,onto,ss,ts⟩ := range t (vt t tv)
  obtain_dep ⟨P,P',hp,pp,hp'⟩ := move_cut_l Z f src.level sh ss
  obtain_dep ⟨B,bh,bw,sub⟩ := src.short_trace_l Z kd sh fh fn onto hp
  obtain_dep ⟨B',_,bb⟩ := f.inject.1.2.2 B bh
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have tr := s.delta (φ := dj_meet_below_m (.bound 0) (.bound 1))
    (.forallMem _ (.forallMem _ (.mem ..))) (dj_meet_below_m_freeClosed _ _ rfl rfl)
    (ρ P B) (ρ P' B') (Fin.cases pp (fun _ => bb))
  have out : Dj_meet_below_d P' B' := (dj_meet_below_sat_l (ρ P' B') _ _).mp
    (tr.mp ((dj_meet_below_sat_l (ρ P B) _ _).mpr sub))
  exact ⟨B,B',bw,bb,out t (hp'.2 _ ts tv)⟩

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
