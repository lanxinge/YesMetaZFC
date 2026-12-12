import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 带谓词系统的直极限关系和传递坍塌

商的对角边保留谓词。去掉这些边得到隶属关系；每个分量的外延性沿共同后继
传给这个关系。良基时只坍塌隶属边，再由同一坍塌图把对角边读成实际集合谓词。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 有限个代表可一同移到指定阶段以后的同一分量。 -/
theorem Di_system_d.finite_future_l {J L A p T R : M.Domain} (h : Di_system_d J L A p T R)
    {i : M.Domain} (hi : M.mem i J) {n} (u : Fin n → M.Domain) (hu : ∀ j, M.mem (u j) A) :
    ∃ k, M.mem k J ∧ Rd_entry_d i k L ∧ ∃ v : Fin n → M.Domain,
      ∀ j, Rd_entry_d (v j) k p ∧ Rd_entry_d (u j) (v j) T := by
  induction n with
  | zero => exact ⟨i, hi, h.order.refl i hi, Fin.elim0, fun j => j.elim0⟩
  | succ n ih =>
    obtain_dep ⟨j, hj, ij, v, vv⟩ := ih (fun r => u r.succ) (fun r => hu r.succ)
    obtain_dep ⟨s, hs, us⟩ := h.index.2.1 (u 0) (hu 0)
    obtain_dep ⟨k, hk, jk, sk⟩ := h.order.directed j s hj hs
    obtain_dep ⟨w, wk, uw⟩ := h.total (u 0) s k us sk
    have lifts r := h.total (v r) j k (vv r).1 jk
    let f r := Classical.choose (lifts r)
    have data r := Classical.choose_spec (lifts r)
    exact ⟨k, hk, h.order.trans i j k ij jk, Fin.cases w f,
      Fin.cases ⟨wk, uw⟩ (fun r => ⟨(data r).1, h.comp (u r.succ) (v r) (f r) (vv r).2 (data r).2⟩)⟩

set_predicate Di_mem_d / di_mem_m (C S E) in M :=
  ⟪(∀ p ∈ E, ∃ x y, kpair_sat_l(p, x, y)) ∧
    (∀ x y, rd_entry_sat_l(x, y, E) ↔ x ∈ C ∧ y ∈ C ∧ rd_entry_sat_l(x, y, S) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(x, y))⟫

theorem di_mem_exists_l (k : M.Models KP) (C S : M.Domain) : ∃ E, Di_mem_d C S E := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (Formula.extensionalNe (.bound 1) .newest)
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) (.neg (.atom ..)) }
  obtain_dep ⟨E, e⟩ := rw_rel_exists_l k φ ⟨fun _ => S, fun _ => S⟩ C
  refine ⟨E, ?_, fun x y => (e.entry_l k).trans (and_congr_right fun _ => and_congr_right fun _ => by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, rd_entry0_sat_l k.1, Formula.extensionalNe,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq k.1]; rfl)⟩
  intro p hp
  obtain_dep ⟨x, _, y, _, pair, _⟩ := (e p).mp hp
  exact ⟨x, y, pair⟩

theorem Di_mem_d.unique_l (k : M.Models KP) {C S E F : M.Domain}
    (e : Di_mem_d C S E) (f : Di_mem_d C S F) : E = F := by
  have sub {E F} (a : Di_mem_d C S E) (b : Di_mem_d C S F) : M.MemberSubset E F := by
    intro p hp
    obtain_dep ⟨x, y, xp⟩ := a.1 p hp
    obtain_dep ⟨q, xq, hq⟩ := (b.2 x y).mpr ((a.2 x y).mp ⟨p, xp, hp⟩)
    exact kpair_unique_l M k.1 xq xp ▸ hq
  exact k.1.eq_of_same_members _ _ fun p => ⟨sub e f p, sub f e p⟩

/-- 任意两个已移至同一分量的代表可在那里读取商的真隶属。 -/
theorem di_mem_at_l {J L A p T R q C S E x y u v B D i : M.Domain}
    (h : Di_system_d J L A p T R) (lim : Di_limit_d A p T R q C S) (mem : Di_mem_d C S E)
    (hx : Rd_entry_d x B q) (hy : Rd_entry_d y D q) (hu : Rd_entry_d u i p) (hv : Rd_entry_d v i p)
    (hxu : Rd_entry_d x u T) (hyv : Rd_entry_d y v T) :
    Rd_entry_d B D E ↔ Rd_entry_d u v R ∧ u ≠ v := by
  obtain_dep ⟨B', _, uq⟩ := lim.projection.2.1 u (h.index.bound_l hu).1
  obtain_dep ⟨D', _, vq⟩ := lim.projection.2.1 v (h.index.bound_l hv).1
  have e := lim.commute_l h hxu hx uq
  have d := lim.commute_l h hyv hy vq
  subst B' D'
  exact (mem.2 B D).trans ((and_iff_right (lim.projection.bound_l hx).2).trans
    ((and_iff_right (lim.projection.bound_l hy).2).trans
      (and_congr ((lim.relation x y B D hx hy).trans (h.rel_at_l hu hv hxu hyv))
        (not_congr ((lim.kernel u v B D uq vq).trans (h.eq_at_l hu hv))))))

theorem di_mem_ext_l {J L A p T R q C S E : M.Domain}
    (h : Di_system_d J L A p T R) (lim : Di_limit_d A p T R q C S) (mem : Di_mem_d C S E)
    (ext : ∀ i u v, Rd_entry_d u i p → Rd_entry_d v i p →
      (∀ w, Rd_entry_d w i p → ((Rd_entry_d w u R ∧ w ≠ u) ↔ (Rd_entry_d w v R ∧ w ≠ v))) → u = v) :
    Wc_ext_d C E := by
  intro B hB D hD same
  obtain_dep ⟨x, hx⟩ := (lim.range B).mp hB
  obtain_dep ⟨y, hy⟩ := (lim.range D).mp hD
  obtain_dep ⟨i, u, v, hu, hv, hxu, hyv⟩ := h.common_l (lim.projection.bound_l hx).1 (lim.projection.bound_l hy).1
  have eq := ext i u v hu hv fun w hw => by
    obtain_dep ⟨K, hK, wk⟩ := lim.projection.2.1 w (h.index.bound_l hw).1
    have stay := h.identity w (h.index.bound_l hw).1
    exact (di_mem_at_l h lim mem wk hx hw hu stay hxu).symm.trans
      ((same K hK).trans (di_mem_at_l h lim mem wk hy hw hv stay hyv))
  exact (lim.kernel x y B D hx hy).mpr ⟨u, hxu, eq.symm ▸ hyv⟩

set_predicate Di_mark_d / di_mark_m (S Y F V) in M :=
  ⟪∀ y, y ∈ V ↔ y ∈ Y ∧ ∃ B, rd_entry_sat_l(B, y, F) ∧ rd_entry_sat_l(B, B, S)⟫

theorem di_mark_exists_l (Z : M.Models ZF) (S Y F : M.Domain) : ∃ V, Di_mark_d S Y F V := by
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj
    (rd_entry_m .newest (.bound 1) (.bound 2)) (rd_entry_m .newest .newest (.bound 3))) }
  obtain_dep ⟨V, h⟩ := ZF.separation_exists_d Z φ ⟨Fin.cases F (fun _ => S), fun _ => Y⟩ Y
  exact ⟨V, fun y => (h y).trans (and_congr_right fun _ => by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry_sat_l Z.1]; rfl)⟩

theorem di_mark_read_l {C S E Y F V B y : M.Domain} (hF : Wc_iso_d C E Y F)
    (mark : Di_mark_d S Y F V) (b : Rd_entry_d B y F) : M.mem y V ↔ Rd_entry_d B B S := by
  have hy := (hF.function.bound_l b).2
  refine ⟨fun hv => ?_, fun hb => (mark y).mpr ⟨hy, B, b, hb⟩⟩
  obtain_dep ⟨_, a, ha, diag⟩ := (mark y).mp hv
  exact hF.injective a (hF.function.bound_l ha).1 B (hF.function.bound_l b).1 y hy ha b ▸ diag

/-- 坍塌后的带谓词结构与原商的带对角关系同构。 -/
theorem di_pred_collapse_l (Z : M.Models ZF) {C S E : M.Domain}
    (ne : ∃ x, M.mem x C) (mem : Di_mem_d C S E) (ext : Wc_ext_d C E) (wf : Wf_rel_d C E) :
    ∃ Y F V c R, Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y V R ∧
      ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b S ↔ Rd_entry_d x y R) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨Y, F, iso⟩ := wc_iso_exists_l k (ZF.separates_l Z) wf ext
  obtain_dep ⟨V, mark⟩ := di_mark_exists_l Z S Y F
  obtain_dep ⟨a, ha⟩ := ne
  obtain_dep ⟨x, hx, _⟩ := iso.function.2.1 a ha
  obtain_dep ⟨c, R, pred⟩ := spred_exists_l (kp_pair_l k) Z ⟨x, hx⟩ (fun y hy => ((mark y).mp hy).1)
  refine ⟨Y, F, V, c, R, iso, mark, pred, ?_⟩
  intro a b x y ax by'
  obtain ⟨ha, hx⟩ := iso.function.bound_l ax
  obtain ⟨hb, hy⟩ := iso.function.bound_l by'
  have e : a = b ↔ x = y := ⟨fun h => (fn0_function_l k iso.function).1.2 a x y ax (h.symm ▸ by'),
    fun h => iso.injective a ha b hb x hx ax (h.symm ▸ by')⟩
  have mem' := (iso.member a ha b hb x hx y hy ax by').symm.trans
    ((mem.2 a b).trans ((and_iff_right ha).trans (and_iff_right hb)))
  have diag := di_mark_read_l iso mark ax
  refine (Iff.trans ?_ ((pred.2.2 x y).trans ((and_iff_right hx).trans (and_iff_right hy))).symm)
  classical
  exact ⟨fun h => if eq : a = b then Or.inr ⟨e.mp eq, diag.mpr (eq.symm ▸ h)⟩ else Or.inl (mem'.mpr ⟨h, eq⟩),
    fun h => h.elim (fun hm => (mem'.mp hm).1) (fun ⟨eq, hd⟩ => (e.mpr eq) ▸ diag.mp hd)⟩

end YesMetaZFC.SetTheory.Internal
