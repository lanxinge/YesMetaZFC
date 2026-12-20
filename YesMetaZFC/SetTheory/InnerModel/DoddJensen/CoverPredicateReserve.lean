import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateDescent
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 早期壳预留下降链的目标坐标

用外部上界 μ 搜索首个遗漏。谓词、层和高度均按早期图取原像，
不要求早期图固定谓词。把候选放宽到宏后继中的任意函数图，边仍须由低层中的正表见证。
因此只预留一份反证就能同时处理普通函数与任意测试等级，不用在早期壳计算最小等级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ τ R N j O η P L a X Y r D E : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (l : M.Models KP)

/-- 首次性只需比较给定的三个层。 -/
set_predicate Dj_first0_d / dj_first0_m (P η L a X Y) in M using l,l.1 :=
  ⟪KP.ord0_sat_l(a) ∧ η ⊆ a ∧ Ja_value_d(P,a,X) ∧ ja_step_sat_l(P,X,Y) ∧
    (∀ v ∈ η, ∀ x ∈ X, Ra_bounded_d(v,x) → x ∈ L) ∧
    ∃ v ∈ η, ∃ x ∈ Y, Ra_bounded_d(v,x) ∧ x ∉ L⟫

set_predicate Dj_gap_scan_d / dj_gap_scan_m (ω μ τ R N j O) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ η P L, rd_entry0_sat_l(η,τ,j) ∧ rd_entry0_sat_l(P,R,j) ∧ rd_entry0_sat_l(L,N,j) ∧
    Ja_value_d(P,η,L) ∧ ∃ a ∈ μ, ∃ X Y, Dj_first0_d(P,η,L,a,X,Y) ∧
    ∃ r w, Formula.satisfies_isRestriction_iff(r,j,L) ∧ Dj_gap_bad_d(ω,η,Y,r,w,O)⟫

set_predicate Dj_gap_reserve_d / dj_gap_reserve_m (ω μ τ R N j O) in M using l :=
  ⟪Dj_gap_scan_d(ω,μ,τ,R,N,j,O) ∨ ((¬ ∃ U, Dj_gap_scan_d(ω,μ,τ,R,N,j,U)) ∧ ∀ x, x ∉ O)⟫

end

theoremₛ dj_first0_iff_l :
    Dj_first0_d P η L a X Y ↔ Ra_first_gap_d P η L a X Y := by
  constructor
  · rintro ⟨oa,le,lx,step,old,new⟩
    exact ⟨oa,le,lx,step,fun _ _ hi hx => old _ hi _ hx,new⟩
  · intro g
    exact ⟨g.ordinal,g.above,g.level,g.step,fun _ hi _ hx => g.old hi hx,g.new⟩

/-- 早期图无需满足最小反例的各项归约。搜索失败时取空集。 -/
theoremₛ dj_gap_reserve_l (hw : M.IsOmega ω) (μ τ R N j : M.Domain) :
    ∃ O, Dj_gap_reserve_d k ω μ τ R N j O ∧ M.CardinalLessOrEqual I O ω := by
  by_cases h : ∃ O, Dj_gap_scan_d k ω μ τ R N j O
  · obtain_dep ⟨O,scan⟩ := h
    refine ⟨O,.inl scan,?_⟩
    have witness : ∃ η X r w, Dj_gap_bad_d ω η X r w O := by balance via [scan]
    obtain_dep ⟨_,_,_,_,bad⟩ := witness
    obtain_dep ⟨_,_,raw,fn,_,pts⟩ := dj_gap_bad_iff_l.mp bad
    obtain_dep ⟨C,hc,small⟩ := raw.points_l Z hw fn
    have eq := Z.1.eq_of_same_members C O fun t => (hc t).trans (pts t).symm
    exact eq ▸ small
  · obtainₛ O,empty := ⟪∅[M]⟫
    exact ⟨O,.inr ⟨h,empty⟩,ZF.exists_inclusionInjection Z I (fun x hx => (empty x hx).elim)⟩

namespace Dj_gap_reserve_d
variable {B V : M.Domain} (res : Dj_gap_reserve_d k ω μ τ R N j O)
  (inj : M.IsSetInjectionFromTo I j B V) (et : Rd_entry_d η τ j) (pr : Rd_entry_d P R j)
  (ln : Rd_entry_d L N j) (lev : Ja_value_d P η L) (am : M.mem a μ)
  (gap : Ra_first_gap_d P η L a X Y) (cut : M.IsRestrictionOf I r j L)
include res inj et pr ln lev am gap cut

/-- 给定一条压回来的反证，取回预留时自行选取的反证。两条链可以不同。 -/
theoremₛ replay_l {w C} (bad : Dj_gap_bad_d ω η Y r w C) : ∃ w', Dj_gap_bad_d ω η Y r w' O := by
  have scan : Dj_gap_scan_d k ω μ τ R N j C :=
    ⟨η,P,L,et,pr,ln,lev,a,am,X,Y,dj_first0_iff_l.mpr gap,r,w,cut,bad⟩
  obtain_dep ⟨b,Q,H,bt,qr,hn,_,d,_,U,W,first,s,z,part,test⟩ :=
    res.resolve_right fun skip => skip.1 ⟨C,scan⟩
  obtain rfl := inj.2 b η τ bt et
  obtain rfl := inj.2 Q P R qr pr
  obtain rfl := inj.2 H L N hn ln
  obtain ⟨_,_,rfl⟩ := gap.unique_l K (dj_first0_iff_l.mp first)
  obtain rfl := Structure.IsRestrictionOf.eq Z.1 part cut
  exact ⟨z,test⟩

/-- 后壳逐点收到预留坐标，且中间图在早期低层上交换时，原始提升关系良基。 -/
theoremₛ well_founded_l {A B' σ p U : M.Domain} {Φ Ψ : List Lr_formula}
    (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (src : Lr_map_d k ω A σ Φ) (dst : Lr_map_d k ω B' p Ψ)
    (yu : Rd_entry_d Y U σ)
    (commute : ∀ ⦃x z⦄, M.mem x L → Rd_entry_d x z j → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p)
    (hit : ∀ s, M.mem s O → ∃ u, Rd_entry_d u s p) (raw : Dj_gap_raw_d η Y Y r D E) : Wf_rel_d D E := by
  apply wf_of_no_desc_l Z dc
  intro w fn desc
  obtain_dep ⟨C,pts,_⟩ := raw.points_l Z hw fn
  obtain_dep ⟨z,bad⟩ := res.replay_l Z inj et pr ln lev am gap cut
    (dj_gap_bad_iff_l.mpr ⟨D,E,raw,fn,desc,pts⟩)
  obtain_dep ⟨_,_,h,f,down,points⟩ := dj_gap_bad_iff_l.mp bad
  obtain_dep ⟨_,_,_,S,_,_,_,_,s,_⟩ := src.graph
  obtain_dep ⟨_,_,_,T,_,_,_,_,t,_⟩ := dst.graph
  have left : Ra_delta_map_d k A S σ := ⟨s.1,fun {_ φ} d c => src.delta_l Z hw φ c d⟩
  have right : Ra_delta_map_d k B' T p := ⟨t.1,fun {_ φ} d c => dst.delta_l Z hw φ c d⟩
  refine h.escape_l Z hw f down left right (fun x z => ⟨Y,src.src_l yu,x.graph,z.graph⟩)
    ?_ (src.trans Y (src.src_l yu)) points hit
  intro x u xg
  obtain ⟨xl,xu'⟩ := (cut.2 _ _).mp xg
  exact commute xl xu'

end Dj_gap_reserve_d
end YesMetaZFC.SetTheory.InnerModel
