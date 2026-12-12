import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitMeasure

/-! # 单测度迭代的极限阶段

实际阶段列保存模型码、过渡图和测度序数列。取商和生成关系无需良基性；
一旦隶属商良基，同一商的传递坍塌继承正规测度和各阶段的 Σ₁ 初等投影。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

structure Dj_lim_diagram_d (I : kpair_convention_l.Interpretation M) (α L Q G K : M.Domain) : Prop where
  relation : It_rel_diagram_d I α L Q G
  linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L
  index_function : M.IsSetFunction I K
  index_domain : M.IsDomainOf I α K
  source : ∀ i c X R, Rd_entry_d i c Q → Smdl_d I c X R →
    ∃ a U A, Rd_entry_d i a K ∧ Dj_stage_d a X U ∧ Ra_cut_d U X A ∧ Spred_d I c X A R
  arrows : ∀ i j f c X A R d Y B S, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
    ∀ (s : Spred_d I c X A R) (t : Spred_d I d Y B S), Spred_s1map_d I c R d S f s.1 t.1
  critical : ∀ i j f a b, It_map_d G i j f → Rd_entry_d i a K → Rd_entry_d j b K → Rd_entry_d a b f

/-- 极限商的良基性足以进入下一次单测度超幂。 -/
theorem dj_jensen_limit_l (Z : M.Models ZF) {α L Q G K : M.Domain}
    (diagram : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (ne : ∃ i, M.mem i α) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ A p H R q c C S E, Dj_limit_raw_d α L Q G A p H R q c C S E ∧
      (Wf_rel_d C E → ∃ Y F V d W P b, Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧
        ∃ dst : Spred_d I d Y V W, Dj_lim_cone_d I α Q G q F Y P ∧ Dj_lim_proj_d α q F P ∧ Dj_stage_d b Y V ∧
          (∀ s : Dj_lim_node_m I Q P, Spred_s1map_d I s.code s.rel d W s.map s.stage.1 dst.1) ∧
          ∀ i a f, Rd_entry_d i a K → Rd_entry_d i f P → Rd_entry_d a b f) := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let h := diagram.relation
  have codes i c X S (ic : Rd_entry_d i c Q) (sm : Smdl_d I c X S) :
      ∃ V, M.TransitiveSet X ∧ Spred_d I c X V S := by
    obtain_dep ⟨a, U, V, _, st, _, pred⟩ := diagram.source i c X S ic sm
    obtain_dep ⟨η, _, hy⟩ := st.level
    exact ⟨V, ja_value_trans_l Kp hy, pred⟩
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, raw⟩ := dj_limit_raw_l Z h ne diagram.linear codes
  have sys := raw.1
  have lim := raw.2.1
  have sm := (smdl0_iff_l k).mp raw.2.2.2.1
  have mem := raw.2.2.2.2.1
  have ext := raw.2.2.2.2.2
  refine ⟨A, p, H, R, q, c, C, S, E, raw, ?_⟩
  intro wf
  obtain_dep ⟨Y, F, V, d, W, P, iso, mark, dst, cone, proj⟩ := dj_limit_realize_l Z h sys lim sm mem ext wf
  have access := dj_lim_access_l Z h sys lim mem iso mark cone
    (fun i c X S ic st => (codes i c X S ic st).imp fun _ h => h.2)
  have move : Dj_lim_s1transport_d I Q G P := fun p cp dp s t g map =>
    (diagram.arrows s.index t.index g s.code s.carrier s.pred s.rel
      t.code t.carrier t.pred t.rel map s.code_in t.code_in s.stage t.stage).source p cp dp
  have indices i b c X R (ib : Rd_entry_d i b K) (ic : Rd_entry_d i c Q) (sm : Smdl_d I c X R) :
      M.IsOrdinal b ∧ M.mem b X := by
    obtain_dep ⟨a, U, V, ia, st, _, _⟩ := diagram.source i c X R ic sm
    exact diagram.index_function.2 i a b ia ib ▸ ⟨st.ordinal, st.index⟩
  obtain_dep ⟨b, hb, ob, crit⟩ := dj_lim_index_l Z h ne diagram.linear
    (fun i c X S ic sm => (codes i c X S ic sm).imp fun _ h => h.2)
    diagram.index_domain indices diagram.critical sys lim mem iso mark cone
  have measured (s : Dj_lim_node_m I Q P) : Dj_lim_measured_d s b := by
    obtain_dep ⟨a, U, A, ia, st, cut, pred⟩ := diagram.source s.index s.code s.carrier s.rel s.code_in s.stage.1
    have eq : A = s.pred := Z.1.eq_of_same_members A s.pred fun x =>
      ((spred_read_l I k pred x x).1).symm.trans (spred_read_l I k s.stage x x).1
    exact ⟨a, U, st, eq ▸ cut, crit s.index a s.map ia s.map_in⟩
  have levels (s : Dj_lim_node_m I Q P) : Ra_level_d s.pred s.carrier := by
    obtain_dep ⟨a, U, st, cut, _⟩ := measured s
    obtain_dep ⟨η, oη, hx⟩ := st.level
    exact ⟨η, oη, ja_value_congr_l Kp oη hx fun t ht =>
      (((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht)).symm⟩
  obtain_dep ⟨i, hi⟩ := ne
  obtain_dep ⟨ci, ic⟩ := (h.model_domain i).mp hi
  obtain_dep ⟨X, Si, mi⟩ := h.models i ci ic
  obtain_dep ⟨Ai, _, smi⟩ := codes i ci X Si ic mi
  obtain_dep ⟨f, iff'⟩ := (cone.domain i).mp hi
  let root : Dj_lim_node_m I Q P := ⟨i, ci, X, Ai, Si, f, ic, iff', smi⟩
  have st : Dj_stage_d b Y V := ⟨dj_lim_level_l dst access move root Z iso.transitive levels, ob, hb,
    dj_lim_ultra_l Z dst access move root iso.transitive measured,
    dj_lim_normal_l Z dst access move root iso.transitive measured,
    dj_lim_tails_l Z dst access move root iso.transitive measured⟩
  exact ⟨Y, F, V, d, W, P, b, iso, mark, dst, cone, proj, st,
    fun s => dj_lim_s1map_l (dst := dst) k access move s, crit⟩

end YesMetaZFC.SetTheory.InnerModel
