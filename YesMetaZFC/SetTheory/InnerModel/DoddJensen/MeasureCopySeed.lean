import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCopyOrder

/-! # 后继复制把旧临界点送到对应的旧临界点

旧临界点由恒等函数代表。转移恒等函数的有界定义后，直接在商中使用复制方程。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X U δ Y V X' Y' j q p F : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_identity_d / dj_identity_m (κ f) in M using e :=
  ⟪Fn0_d(κ,κ,f) ∧ ∀ i ∈ κ, rd_entry0_sat_l(i,i,f)⟫

include Z

private theoremₛ Dj_identity_d.unique_l {f g} (a : Dj_identity_d κ f) (b : Dj_identity_d κ g) :
    f = g := by
  have h {f} (s : Dj_identity_d κ f) (x y) : Rd_entry_d x y f ↔ M.mem x κ ∧ y = x := by
    refine ⟨fun xy => ?_, fun ⟨xk, e⟩ => e.symm ▸ s.2 x xk⟩
    obtain ⟨xk, yk⟩ := s.1.bound_l xy
    exact ⟨xk, s.1.2.2 x xk y yk x xk xy (s.2 x xk)⟩
  exact (fn0_function_l k a.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k b.1).1.1
    fun x y => (h a x y).trans (h b x y).symm

private theoremₛ Dj_succ_rep_d.identity_l (st : Dj_stage_d κ X U)
    (rep : Dj_succ_rep_d κ X U X' p F) :
    ∃ f, M.mem f X ∧ Dj_identity_d κ f ∧ Dj_real_rep_d p F f κ := by
  obtain_dep ⟨_, _, _, _, _, raw, iso⟩ := rep
  obtain_dep ⟨_, oa, lev⟩ := st.level
  have m := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨f, B, _, _, read, fb, bk, _⟩ :=
    dj_seed_l Z oa lev st.ordinal st.index st.ultra st.normal st.tails raw.2.1 raw.2.2.1 m iso
  obtain ⟨fx, fn⟩ := (raw.2.2.1 f).mp (m.map.projection.input_mem_of_pairMember fb)
  have id : Fn0_d κ κ f := fn.retarget_l fun i y iy => by
    obtain ⟨ik, rfl⟩ := (read i y).mp iy
    exact ik
  exact ⟨f, fx, ⟨id, fun i hi => (read i i).mpr ⟨hi, rfl⟩⟩, B, fb, bk⟩

theoremₛ Dj_succ_copy_d.seed_l (left : Dj_stage_d κ X U) (right : Dj_stage_d δ Y V)
    (base : Dj_base_d k κ X U δ Y V j) (copy : Dj_succ_copy_d κ X U X' δ Y V Y' j q) :
    Rd_entry_d κ δ q := by
  obtain_dep ⟨_, _, _, _, a, b, _, cmp⟩ := copy
  obtain_dep ⟨f, fx, id, fr⟩ := a.identity_l Z left
  obtain_dep ⟨g, _, id', gr⟩ := b.identity_l Z right
  obtain_dep ⟨v, _, fv⟩ := (base.inject_l Z).1.2.2 f fx
  let φ := dj_identity_m (.newest : Term 2) (.bound 1)
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have sat a b : Formula.satisfies (ρ a b) φ ↔ Dj_identity_d a b := dj_identity_sat_l Z.1 ..
  have eq := base.delta_l Z (p := φ) (.conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..)))
    (by simp -implicitDefEqProofs [φ]) (ρ κ f) (ρ δ v) (Fin.cases base.move (fun _ => fv))
  have vg := ((sat δ v).mp (eq.mp ((sat κ f).mpr id))).unique_l Z id'
  exact (cmp κ δ).mpr ⟨f, g, fr, vg ▸ fv, gr⟩

/-- 临界点在紧邻后继上由恒等类搬运，随后两边的箭头分别固定这两个旧序数。 -/
theoremₛ Dj_copy_record_d.seeds_l
    {a B W b T H α L Q G R V Q' G' R' V' J t i n x y g}
    (s : Dj_history_d k a B W α L Q G R V) (h : Dj_history_d k b T H α L Q' G' R' V')
    (wb : M.MemberSubset W B) (ht : M.MemberSubset H T)
    (rec : Dj_copy_record_d k α Q G R V Q' G' R' V' t J)
    (ng : Rd_entry_d n g J) (iv : M.mem i n) (ix : Rd_entry_d i x R) (iy : Rd_entry_d i y R') :
    Rd_entry_d x y g := by
  have copy := (dj_copy_check_iff_l Z s h).mp rec.1
  have hn := (copy.domain n).mpr ⟨g, ng⟩
  have oa := s.diagram.order.ordinal
  have hi := oa.transitive n hn i iv
  obtain_dep ⟨u, _, step⟩ := KP.ordinal_successor_l k (oa.mem hi)
  have un := dj_successor_le_l k (oa.mem hi) (oa.mem hn) step iv
  have hu : M.mem u α := un.elim (fun e => e.symm ▸ hn) (oa.transitive n hn u)
  obtain_dep ⟨p, ip⟩ := (copy.domain i).mp hi
  obtain_dep ⟨r, ur⟩ := (copy.domain u).mp hu
  obtain_dep ⟨_, A, F, c, S, _, D, P, d, E, _, _, si, ti, _, _, next⟩ :=
    rec.2.2.1 i u p r ip ur step
  obtain rfl := s.index_function.2 i x _ ix si.1
  obtain rfl := h.index_function.2 i y _ iy ti.1
  have src := (s.trace_model_l Z wb si).2
  have dst := (h.trace_model_l Z ht ti).2
  have l := (s.stages _ _ _ _ _ _ si).1
  have w := (h.stages _ _ _ _ _ _ ti).1
  obtain_dep ⟨_, _, ly⟩ := w.level
  have base : Dj_base_d k x A F y D P p := ⟨l.level, ja_value_trans_l (ZF.models_kpi_l Z) ly,
    ⟨c, S, d, E, src, dst, copy.stages i p c A F S d D P E ip si.2.2.1 ti.2.2.1 src dst⟩,
    copy.critical i p x y ip ix iy⟩
  have xy := next.seed_l Z l w base
  obtain_dep ⟨_, ua⟩ := (s.index_domain u).mp hu
  obtain_dep ⟨_, ub⟩ := (h.index_domain u).mp hu
  obtain_dep ⟨v, ev⟩ := s.map_l hu hn un
  obtain_dep ⟨w, ew⟩ := h.map_l hu hn un
  exact copy.square u n r g v w ur ng ev ew x y x y xy
    (s.fixed_l Z ev ua (s.index_lt_l Z step.predecessor_mem ix ua))
    (h.fixed_l Z ew ub (h.index_lt_l Z step.predecessor_mem iy ub))

end YesMetaZFC.SetTheory.InnerModel
