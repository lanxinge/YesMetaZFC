import YesMetaZFC.Model.SetTheory.Multiverse.Forcing
import YesMetaZFC.Model.SetTheory.Multiverse.Generic
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension

/-! # 观察者内的集合力迫码与原名字商

商图的等号给出同一名字值的唯一读法，成员原子给出隶属同构。因此集合码
所表示的一步扩张，确实是脱殊复宇宙所用的那一步。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} {I : kpair_convention_l.Interpretation H}
  {M N : Mv_code_m I} {B R z : M.native_l.Domain} {G : H.Domain}

theorem mv_set_iso_l (Z : M.native_l.Models ZF) (O : Cond_order_d M.native_l B R z)
    (h : Mv_set_extension_d M N B R z G) :
    Mv_iso_d (extension_l M.native_l Z B R z (fun p => H.mem p.val G)) N.native_l := by
  obtain ⟨g, _, q, v⟩ := h
  let U := fun p : M.native_l.Domain => H.mem p.val G
  let E := extension_l M.native_l Z B R z U
  let read (x : E.Domain) (y : N.native_l.Domain) := ∃ t : {t // Name_d M.native_l B t},
    Qval_d M.native_l B R z U t.val x ∧ H.PairMember I t.val.val y.val q
  have total (x : E.Domain) : ∃ y, read x y := by
    obtain ⟨t, ht, tx⟩ := value_name_l x
    obtain ⟨y, ty⟩ := v.total ⟨t, ht⟩
    exact ⟨y, ⟨t, ht⟩, tx, ty⟩
  have atoms {x x' : E.Domain} {y y' : N.native_l.Domain} (a : read x y) (b : read x' y') :
      (y = y' ↔ x = x') ∧ (N.native_l.mem y y' ↔ E.mem x x') := by
    obtain ⟨s, sx, sy⟩ := a
    obtain ⟨t, tx, ty⟩ := b
    obtain ⟨eq, mem⟩ := v.atoms s t y y' sy ty
    exact ⟨eq.trans (qval_eq_l O Z g sx tx), mem.trans (qval_mem_forcing_l O Z g sx tx)⟩
  obtain ⟨j, hj⟩ := Classical.axiomOfChoice total
  refine ⟨j, fun x y => (atoms (hj x) (hj y)).2.symm, fun {x y} => (atoms (hj x) (hj y)).1.mp,
    fun y => ?_, fun a => a.elim⟩
  obtain ⟨t, ty⟩ := v.onto y
  obtain ⟨x, tx⟩ := name_value_l (R := R) (z := z) (U := U) t.property
  exact ⟨x, (atoms (hj x) (show read x y from ⟨t, tx, ty⟩)).1.mpr rfl⟩

theorem gm_coded_step_l (m : M.native_l.Models ZFC) (n : N.native_l.Models ZFC)
    (O : Cond_order_d M.native_l B R z) (h : Mv_set_extension_d M N B R z G) :
    Gm_step_d ⟨M.native_l, m⟩ ⟨N.native_l, n⟩ :=
  ⟨B, R, z, _, O, h.1, mv_set_iso_l (ZFC.models_zf_l m) O h⟩

/-- 将传递集合世界上已有的背景名字商直接构造成一个扩张世界码。 -/
theorem mv_transitive_extension_l (Z : H.Models ZF) {W : Mv_code_m (kp_pair_l (ZF.modelsKP Z))}
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) W.code W.carrier W.rel) (tr : H.TransitiveSet W.carrier)
    (T : W.native_l.Models ZF) {D L o : W.native_l.Domain} {G : H.Domain}
    (O : Cond_order_d W.native_l D L o) (hg : Gset_d D.val L.val o.val W.carrier G) :
    ∃ K, Mv_set_extension_d W K D L o G := by
  let J := kp_pair_l (ZF.modelsKP Z)
  let U := fun p : W.native_l.Domain => H.mem p.val G
  obtain ⟨sub, gen⟩ := (src.generic_code_l J Z.1 tr (ZF.modelsKP T) D L o G).mp hg
  obtain ⟨A, q, C, S, Q⟩ := bg_quotient_l Z src tr T O hg
  obtain ⟨t, ht⟩ := zf_name_exists_l (B := D) T
  obtain ⟨a, ha, _⟩ := Q.function.2.1 t.val ((Q.names t).mpr ht)
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env H 1 := ⟨fun _ => S, fun _ => S⟩
  have rd x y : φ.denote ρ x y ↔ Rd_entry_d x y S := by
    simp only [φ, schema_eval, rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨c, R', code, edges⟩ := smdl_exists_l J Z φ ρ ⟨a, ha⟩
  let K : Mv_code_m J := ⟨c, C, R', code⟩
  refine ⟨K, gen, fun x hx => tr D.val D.property x (sub x hx), q, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨x, hx, sx⟩ := Q.function.2.1 s.val.val ((Q.names s.val).mpr s.property)
    exact ⟨⟨x, hx⟩, sx⟩
  · intro x
    obtain ⟨s, sx⟩ := Q.onto x.val x.property
    have sa := (Q.function.bound_l sx).1
    let t : W.native_l.Domain := ⟨s, Q.inside s sa⟩
    exact ⟨⟨t, (Q.names t).mp sa⟩, sx⟩
  · intro s t x y sx ty
    obtain ⟨a, sa⟩ := name_value_l (R := L) (z := o) (U := U) s.property
    obtain ⟨b, tb⟩ := name_value_l (R := L) (z := o) (U := U) t.property
    have eq := Q.kernel _ _ _ _ _ _ sa tb sx ty
    have mem := Q.member _ _ _ _ _ _ sa tb sx ty
    refine ⟨(show x = y ↔ x.val = y.val from ⟨congrArg Subtype.val, Subtype.ext⟩).trans
      (eq.trans (qval_eq_l O T gen sa tb).symm), ?_⟩
    exact (edges x.val y.val).trans ((and_iff_right x.property).trans ((and_iff_right y.property).trans
      ((rd x.val y.val).trans (mem.trans (qval_mem_forcing_l O T gen sa tb).symm))))

end YesMetaZFC.SetTheory.Multiverse
