import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerRecord

/-! # 从载体和解释谓词收集任意内部有限级的图、投射与缺表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j P i x a b r A t h D F p α β m : M.Domain}
variable {B W G ρ σ θ K C z τ q n l η : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (ot : M.IsOrdinal θ) (ht : Ra_height_d θ Y)
    (read : ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z))
include Z hw ob ly ot ht read
variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (yx : M.mem Y X) (px : M.mem P X)
include yx px

/-- 对模型内的行号在 ω 上归纳。所有前行的图和投射都在 X 中，
并不要求 Y 已经包含这些图。 -/
theoremₛ Rth_level_d.collect_outer_l (outer : Rti_outer_d X) (level : Rth_level_d k ω e Y θ n G ρ) :
    M.mem G X ∧ M.mem ρ X := by
  have tx := ht.in_outer_l Z outer yx
  have sub := outer.trans _ tx
  have proj {i F r} (l : Rth_level_d k ω e Y θ i F r) : M.mem r X :=
    l.unfold_l.2.1.1.elim (fun e => e.symm ▸ tx) (fun h => sub _ h.1)
  apply hw.induction (fun i => ∀ F r, Rth_level_d k ω e Y θ i F r → M.mem F X ∧ M.mem r X)
    ?_ ?_ ?_ n level.unfold_l.1 G ρ level
  · obtainₛ C,law := ⟪i ∈ ω | ∀ F r, Rth_level_d(ω,e,Y,θ,i,F,r) → F ∈ X ∧ r ∈ X⟫
    exact ⟨C,law⟩
  · intro i zero F r l
    exact ⟨Rth_preceding_d.record_l Z hw ob ly ot ht read outer yx px tx px tx (.inl zero) l,proj l⟩
  intro i _ ih j step F r l
  haveₛ⟨D,σ,low,_⟩ := l.prev_l hw step
  haveₛ⟨dx,sx⟩ := ih D σ low
  exact ⟨Rth_preceding_d.record_l Z hw ob ly ot ht read outer yx px tx dx sx
    (.inr ⟨i,step,low⟩) l,proj l⟩

include oa lx

theoremₛ Rth_level_d.collect_l (level : Rth_level_d k ω e Y θ n G ρ) :
    M.mem G X ∧ M.mem ρ X :=
  level.collect_outer_l Z hw ob ly ot ht read yx px
    ((show Ra_level_d A X from ⟨_,oa,lx⟩).table_domain_l Z)

omit oa lx in
/-- 从传递且有界分离的外层重建任意整表，允许该表在小载体中缺失。 -/
theoremₛ Rth_table_d.collect_outer_l (outer : Rti_outer_d X) (ay : M.mem a Y) (py : M.mem p Y)
    (tab : Rth_table_d k ω e Y θ n a p t) : M.mem t X := by
  obtain ⟨D,σ,dx,sx,nw,prev⟩ : ∃ D σ, M.mem D X ∧ M.mem σ X ∧ M.mem n ω ∧
      Rth_preceding_d k ω e Y θ n D σ := by
    rcases tab with ⟨zero,_⟩ | ⟨m,_,D,σ,step,low,_⟩
    · exact ⟨P,P,px,px,hw.empty_mem_l Z.1 zero,.inl zero⟩
    haveₛ⟨dx,sx⟩ := low.collect_outer_l Z hw ob ly ot ht read yx px outer
    haveₛ⟨_,succ,nw⟩ := hw.1.2 _ low.unfold_l.1
    exact ⟨D,σ,dx,sx,succ.eq Z.1 step ▸ nw,.inr ⟨m,step,low⟩⟩
  have tr := outer.trans _ yx
  have nx := tr _ (ja_nat_subset_l Z hw ly ay _ nw)
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ set! (z Y P n D σ a p) ⟪⌜rth_step_query_m⌝ₚ(Y, P, n, D, σ, a, p, z)⟫
    delta0 := deltaₛ rth_step_query_delta_l .. }
  let η := envₛ[Y,P,n,D,σ,a,p]
  have sat z : φ.toUnarySchema.denote η z ↔ Rth_step_query_d Y P n D σ a p z :=
    readₛ rth_step_query_sat_l Z.1 ..
  haveₛ⟨W,wx,sep⟩ := outer.sep φ η (by rowₛ [tr _ ay,tr _ py]) yx
  have sub := tab.bounded_l Z hw (ja_value_closed_l K ob ly).1
    (ja_nat_subset_l Z hw ly ay) (ja_value_trans_l K ly _ ay)
  have eq := Z.1.eq_of_same_members W t fun z => (sep z).trans
    ((and_congr_right fun zy => (sat z).trans
      (prev.query_l Z hw ob ly ot ht read ay py zy tab).symm).trans (and_iff_right_of_imp (sub z)))
  exact eq ▸ wx

theoremₛ Rth_table_d.collect_l (ay : M.mem a Y) (py : M.mem p Y)
    (tab : Rth_table_d k ω e Y θ n a p t) : M.mem t X :=
  tab.collect_outer_l Z hw ob ly ot ht read yx px
    ((show Ra_level_d A X from ⟨_,oa,lx⟩).table_domain_l Z) ay py

end YesMetaZFC.SetTheory.InnerModel
