import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyRecursion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 严格初段的同步迭代仍有严格高度差

源载体自身是大层的一个传递元素，可用作起始复制的值域界。迭代后从该界的
序数截面读出一个目标层中的序数。初等图在序数上不下降，所以此序数无法在小层中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Dj_ord_progress_d / dj_ord_progress_m (f a) in M using k, k.1 :=
  ⟪∀ b, rd_entry0_sat_l(a,b,f) → KP.ord0_sat_l(a) → esp_eq(a,b) ∨ a ∈ b⟫

theorem Spred_s0map_d.ordinal_progress_l (Z : M.Models ZF)
    {X A c R Y B d S f a b : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S f sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (oa : M.IsOrdinal a) (ab : Rd_entry_d a b f) :
    a = b ∨ M.mem a b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 1 := { code := closedₛ dj_ord_progress_m (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat x : φ.denote ρ x ↔ Dj_ord_progress_d f x := readₛ dj_ord_progress_sat_l k ..
  refine (sat a).mp (ZF.mem_ind_l M Z I φ ρ ?_ a) b ab oa
  intro x ih
  apply (sat x).mpr
  intro y xy ox
  have oy := (g.ordinal_l k sx sy tx ty xy).mp ox
  rcases KP.ordinal_trichotomy_l k ox oy with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · obtain_dep ⟨v,_,yv⟩ := g.inject.1.2.2 y (tx x (g.inject.1.input_mem_of_pairMember xy) y gt)
    have vy := (g.mem_l k sx sy yv xy).mp gt
    rcases (sat y).mp (ih y gt) v yv oy with e | yv'
    · exact (KP.mem_irrefl_d k y (e.symm ▸ vy)).elim
    · exact (KP.mem_irrefl_d k y (oy.transitive v vy y yv')).elim

/-- 对同一个测度序数上的严格初段，两条实际迭代在各阶段仍有严格高度差。 -/
theorem dj_initial_strict_iterates_l (Z : M.Models ZF)
    {D Y B X U α L₀ Q₀ G₀ K₀ V₀ L Q G K V i a Y' B' c' R' b X' U' d' S' : M.Domain}
    (h₀ : Dj_history_d (ZF.modelsKP Z) D Y B α L₀ Q₀ G₀ K₀ V₀)
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (init : Dj_initial_d Y B X U) (ne : Y ≠ X)
    (si : Dj_at_d Q₀ K₀ V₀ i a Y' B' c' R') (ti : Dj_at_d Q K V i b X' U' d' S') :
    ∃ ξ, M.IsOrdinal ξ ∧ M.mem ξ X' ∧ ¬ M.mem ξ Y' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  obtain_dep ⟨s,t,os,ot,le,hY,hX,cut⟩ := init
  have yX : M.mem Y X := by
    rcases KP.ordinal_trichotomy_l k os ot with e | lt | gt
    · exact (ne (ja_value_unique_l Kp (e ▸ hY) hX)).elim
    · balance [ja_value_mem_l]
    · exact (KP.mem_irrefl_d k t (le t gt)).elim
  have ty := ja_value_trans_l Kp hY
  have tx := ja_value_trans_l Kp hX
  have hi := (h.index_domain i).mpr ⟨b,ti.1⟩
  obtain_dep ⟨z,zero⟩ := KP.exists_empty k
  have hz := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨i,hi⟩ zero
  obtain_dep ⟨a₀,Y₀,B₀,c,R,s₀⟩ := h₀.at_l hz
  obtain_dep ⟨b₀,X₀,U₀,d,S,t₀⟩ := h.at_l hz
  obtain ⟨ea,ey,eb⟩ := h₀.root z a₀ Y₀ B₀ c R zero s₀
  obtain ⟨ed,ex,eu⟩ := h.root z b₀ X₀ U₀ d S zero t₀
  subst a₀ Y₀ B₀ b₀ X₀ U₀
  obtain_dep ⟨st,P,sY⟩ := h₀.stages z D Y B c R s₀
  obtain_dep ⟨en,Q',sX⟩ := h.stages z D X U d S t₀
  obtain_dep ⟨j, emb, graph, dd⟩ :=
    dj_initial_embedding_l Z ⟨s, t, os, ot, le, hY, hX, cut⟩ st.index sY sX
  have eq := dj_copy_order_l k (h₀.elementary_l Z) (h.elementary_l Z)
  subst L
  obtain_dep ⟨J,rec⟩ := dj_copy_record_exists_l Z h₀ h st en sY sX emb dd
  let m := (dj_copy_check_iff_l Z h₀ h).mp rec.1
  have zi : z = i ∨ M.mem z i := (h.diagram.order.ordinal.compare_eq_l Z.1 hz hi).elim Or.inl
    (fun h => h.elim Or.inr (fun iz => (zero i iz).elim))
  obtain_dep ⟨f,zf⟩ := h.map_l hz hi zi
  obtain_dep ⟨C,cX,YC⟩ := (h.arrow_function_l zf t₀ ti).2.2 Y yX
  obtain_dep ⟨g,ig⟩ := (m.domain i).mp hi
  have bound := rec.range_bounded_l Z h₀ h hz zero yX ty (fun x y xy => ((graph x y).mp xy).2 ▸ ((graph x y).mp xy).1)
    i f C g zf YC ig
  obtain_dep ⟨st',P',sY'⟩ := h₀.stages i a Y' B' c' R' si
  obtain_dep ⟨en',Q'',sX'⟩ := h.stages i b X' U' d' S' ti
  obtain_dep ⟨p,op,hY'⟩ := st'.level
  obtain_dep ⟨q,oq,hX'⟩ := en'.level
  have ty' := ja_value_trans_l Kp hY'
  have tx' := ja_value_trans_l Kp hX'
  have f₁ := (h.elementary_l Z).arrows z i f d X Q' S d' X' Q'' S' zf t₀.2.2.1 ti.2.2.1 sX.2 sX'.2
  have trC := ((f₁.s0_l I).transitive_l I k sX.2 sX'.2 tx tx' YC).mp ty
  obtain_dep ⟨ξ,ξX,mem⟩ := ja_ordinal_part_l Z oq hX' cX
  obtain_dep ⟨η,oη,mem'⟩ := KP.ordinal_part_l k trC
  have oe : ξ = η := Z.1.eq_of_same_members ξ η (fun x => (mem x).trans (mem' x).symm)
  have oξ := oe.symm ▸ oη
  have g₀ := m.stages i g c' Y' P' R' d' X' Q'' S' ig si.2.2.1 ti.2.2.1 sY'.2 sX'.2
  refine ⟨ξ,oξ,ξX,fun ξY => ?_⟩
  obtain_dep ⟨u,_,ξu⟩ := g₀.inject.1.2.2 ξ ξY
  have uξ := (mem u).mpr ⟨bound ξ u ξu,(g₀.ordinal_l k sY'.2 sX'.2 ty' tx' ξu).mp oξ⟩
  exact (g₀.ordinal_progress_l Z sY'.2 sX'.2 ty' tx' oξ ξu).elim
    (fun e => KP.mem_irrefl_d k ξ (e.symm ▸ uξ)) (fun lt => KP.mem_irrefl_d k ξ (oξ.transitive u uξ ξ lt))

end YesMetaZFC.SetTheory.InnerModel
