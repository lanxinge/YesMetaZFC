import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEscape

/-! # 用整段测度迹确定最早的极限层

对能容纳完整测度迹的层取最小高度。此前各层在 K 中均为 κ 小集，
且前驱层中的每个低关系事实上已经属于其中某一层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ Q U a X V b Y : M.Domain}

structure Dj_cutoff_d (k : M.Models KP) (ω κ U V b Y : M.Domain) : Prop where
  limit : M.IsLimitOrdinal b
  layer : Ja_value_d U b Y
  trace : Ra_cut_d U Y V
  iterable : Dj_iterable_d k κ Y V
  before : ∀ c, M.mem c b → ∀ T, Ja_value_d U c T → Dj_small_d k ω κ T
  escape : ∀ T, Dj_small_d k ω κ T → ∃ x, M.mem x V ∧ ¬ M.mem x T

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_small_d.sub_l (Z : M.Models ZF) {ω κ Y T} (hw : M.IsOmega ω)
    (ok : M.IsOrdinal κ) (sm : Dj_small_d (ZF.modelsKP Z) ω κ Y)
    (ct : Dj_core_d (ZF.modelsKP Z) ω T) (ty : M.MemberSubset T Y) :
    Dj_small_d (ZF.modelsKP Z) ω κ T := by
  let D := dj_core_model_l Z ω
  let W := dj_core_zf_l Z hw
  let J := kp_pair_l (ZF.modelsKP W)
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ ok⟩
  let y : D.Domain := ⟨Y, sm.1⟩
  let t : D.Domain := ⟨T, ct⟩
  have sub : D.MemberSubset t y := fun x hx => ty x.val hx
  obtainₛ _, f := ⟪t ↪ y⟫ using J via sub
  obtain_dep ⟨_, g⟩ := dj_small_core_l Z hw (a := y) (d := d) sm
  balance [dj_core_small_l (a := t) (d := d), ZF.exists_compositionInjection]

private set_predicate Dj_has_trace_d / dj_has_trace_m (U V b) in M :=
  ⟪∃ Y, Ja_value_d(U,b,Y) ∧ V ⊆ Y⟫

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (sq : M.IsCartesianProduct I Q κ κ)
  (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (tr : Ra_cut_d U X V)
  (it : Dj_iterable_d k κ X V)
include hw wk sq oa lx tr it

/-- 临界点加一个低关系生成的壳坍塌成原层的一个 K 小初段。 -/
theoremₛ Dj_iterable_d.small_segment_l {p} (px : M.mem p X)
    (rel : M.MemberSubset p κ ∨ M.MemberSubset p Q) :
    ∃ c T, M.IsOrdinal c ∧ Ja_value_d U c T ∧ Dj_small_d k ω κ T ∧ M.mem κ T ∧ M.mem p T := by
  have lev := ja_value_trace_l K oa lx tr
  obtain_dep ⟨b, Y, T, ob, ba, ly, cut, ky, py, _, _, gen⟩ :=
    it.critical_segment_l Z hw oa lev sq px rel
  have part := it.initial_l Z ⟨b, a, ob, oa, ba, ly, lev, cut⟩ ky
  have gen' : Ra_generated_d k ω T Y κ p := by
    obtain_dep ⟨P, β, L, E, cp, oβ, ord, seed, hull⟩ := gen
    have eq := ra_cut_unique_l Z.1 cp cut
    subst P
    exact ⟨T, β, L, E, ⟨fun i hi => ⟨(cut.1 i hi).1, hi⟩, fun _ _ hi => hi⟩, oβ, ord, seed, hull⟩
  have size := part.critical_small_l C hw wk gen'
  have sub := ja_value_mono_l K ba ly lev
  have same i (iy : M.mem i Y) : M.mem i V ↔ M.mem i U :=
    ⟨fun iv => (tr.1 i iv).2, tr.2 i (sub i iy)⟩
  exact ⟨b,Y,ob,ja_value_congr_l K ob ly same,size,ky,py⟩

/-- 若测度迹逃出每个 K 小族，最早容纳它的高度是极限。
论证只用原层的可迭代性，无须给出覆盖反例。 -/
theoremₛ Dj_iterable_d.cutoff_l (esc : ∀ T, Dj_small_d k ω κ T → ∃ x, M.mem x V ∧ ¬ M.mem x T) :
    ∃ b Y, M.MemberSubset b a ∧ Dj_cutoff_d k ω κ U V b Y ∧
      ∀ p, M.mem p X → (M.MemberSubset p κ ∨ M.MemberSubset p Q) → M.mem p Y := by
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => U), fun _ => U⟩
  let φ : UnarySchema 2 := ⟨closedₛ dj_has_trace_m (.bound 2) (.bound 1) .newest⟩
  have read i : φ.denote ρ i ↔ Dj_has_trace_d U V i := readₛ dj_has_trace_sat_l ..
  have top := (read a).mpr ⟨X, lx, fun x hx => (tr.1 x hx).1⟩
  obtain_dep ⟨b, ob, has, first⟩ := ZF.ordinal_min_l Z φ ρ oa top
  obtain_dep ⟨Y, ly, vy⟩ := (read b).mp has
  have ba : M.MemberSubset b a := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact oa.transitive b lt
    · exact (first a gt top).elim
  have st := it.stage_l Z
  have earlier p (px : M.mem p X) (kind : M.MemberSubset p κ ∨ M.MemberSubset p Q) :
      ∃ c T, M.mem c b ∧ Ja_value_d U c T ∧ Dj_small_d k ω κ T ∧ M.mem κ T ∧ M.mem p T := by
    obtain_dep ⟨c,T,oc,lt,small,kt,pt⟩ := it.small_segment_l C hw wk sq oa lx tr px kind
    have cb : M.mem c b := by
      obtain_dep ⟨x, xv, nx⟩ := esc T small
      rcases KP.ordinal_trichotomy_l k oc ob with eq | lt' | gt
      · exact (nx (ja_value_unique_l K ly (eq ▸ lt) ▸ vy x xv)).elim
      · exact lt'
      · exact (nx (ja_value_mono_l K (oc.transitive b gt) ly lt x (vy x xv))).elim
    exact ⟨c, T, cb, lt, small, kt, pt⟩
  have later c (cb : M.mem c b) : ∃ d T, M.mem d b ∧ M.mem c d ∧ Ja_value_d U d T ∧ Dj_small_d k ω κ T := by
    obtain_dep ⟨S, ls⟩ := ja_value_exists_l K U c
    have miss : ∃ x, M.mem x V ∧ ¬ M.mem x S := Classical.byContradiction fun no =>
      first c cb ((read c).mpr ⟨S, ls, fun x xv => Classical.byContradiction fun ns => no ⟨x, xv, ns⟩⟩)
    obtain_dep ⟨x, xv, ns⟩ := miss
    obtain_dep ⟨d, T, db, lt, small, _, xt⟩ :=
      earlier x (tr.1 x xv).1 (.inl (st.ultra.base.bounds x xv))
    refine ⟨d, T, db, ?_, lt, small⟩
    rcases ob.compare_eq_l Z.1 cb db with eq | cd | dc
    · exact (ns (ja_value_unique_l K (eq ▸ ls) lt ▸ xt)).elim
    · exact cd
    · exact (ns (ja_value_mono_l K ((ob.mem cb).transitive d dc) lt ls x xt)).elim
  obtain_dep ⟨i, P, ib, lp, _, kp, _⟩ := earlier κ st.index (.inl (fun _ h => h))
  have lim : M.IsLimitOrdinal b := by
    refine ⟨ob, ⟨i, ib⟩, ?_⟩
    intro c cb
    obtain_dep ⟨d, _, db, cd, _⟩ := later c cb
    exact ⟨d, db, cd⟩
  have cut : Ra_cut_d U Y V := ⟨fun x xv => ⟨vy x xv, (tr.1 x xv).2⟩,
    fun x xy => tr.2 x (ja_value_mono_l K ba ly lx x xy)⟩
  have ky := ja_value_mono_l K (ob.transitive i ib) lp ly κ kp
  have initial : Dj_initial_d Y V X V :=
    ⟨b, a, ob, oa, ba, ja_value_trace_l K ob ly cut, ja_value_trace_l K oa lx tr,
      fun x xv => ⟨vy x xv, xv⟩, fun _ _ h => h⟩
  have smallIt := it.initial_l Z initial ky
  refine ⟨b, Y, ba, ⟨lim, ly, cut, smallIt, ?_, esc⟩, ?_⟩
  · intro c cb S ls
    obtain_dep ⟨d, T, _, cd, lt, small⟩ := later c cb
    have sd := ja_value_mem_l K cd ls lt
    exact small.sub_l Z hw st.ordinal (small.1.transitive_l Z sd) (ja_value_trans_l K lt S sd)
  · intro p px kind
    obtain_dep ⟨c, T, cb, lt, _, _, pt⟩ := earlier p px kind
    exact ja_value_mono_l K (ob.transitive c cb) lt ly p pt

end YesMetaZFC.SetTheory.InnerModel
