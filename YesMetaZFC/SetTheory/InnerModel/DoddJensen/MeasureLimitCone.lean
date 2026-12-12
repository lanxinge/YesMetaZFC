import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitMap
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection

/-! # 极限坍塌的整列阶段投影

先将商投影与坍塌复合成一个代表图，再由标签读取各阶段投影。替代收集
同一张图的全部投影；交换律与覆盖性质仍由原商的代表方程给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Dj_lim_proj_d / dj_lim_proj_m (α q F P) in M using hE :=
  ⟪(∀ u ∈ P, ∃ i f, kpair_sat_l(u, i, f)) ∧
    (∀ i f g, rd_entry0_sat_l(i, f, P) → rd_entry0_sat_l(i, g, P) → Formula.satisfies_extensionalEq_iff_eq(f, g)) ∧
    (∀ i, i ∈ α ↔ ∃ f, rd_entry0_sat_l(i, f, P)) ∧
    (∀ i f, rd_entry0_sat_l(i, f, P) → (∀ u ∈ f, ∃ x y, kpair_sat_l(u, x, y)) ∧
      (∀ x y, rd_entry0_sat_l(x, y, f) ↔ Dj_lim_rep_d(q, F, i, x, y)))⟫

theorem Dj_lim_proj_d.unique_l (k : M.Models KP) {α q F P P' : M.Domain}
    (h : Dj_lim_proj_d α q F P) (h' : Dj_lim_proj_d α q F P') : P = P' := by
  let I := kp_pair_l k
  have sub {P P'} (h : Dj_lim_proj_d α q F P) (h' : Dj_lim_proj_d α q F P') : M.MemberSubset P P' := by
    intro u hu
    obtain_dep ⟨i, f, iu⟩ := h.1 u hu
    have hi := (h.2.2.1 i).mpr ⟨f, u, iu, hu⟩
    obtain_dep ⟨f', v, iv, hv⟩ := (h'.2.2.1 i).mp hi
    have hf := h.2.2.2 i f ⟨u, iu, hu⟩
    have hf' := h'.2.2.2 i f' ⟨v, iv, hv⟩
    have rel : M.IsSetRelation I f := hf.1
    have eq := rel.eq_of_pairMember_iff k.1 hf'.1 fun x y => (hf.2 x y).trans (hf'.2 x y).symm
    exact kpair_unique_l M k.1 (eq.symm ▸ iv) iu ▸ hv
  exact k.1.eq_of_same_members P P' fun u => ⟨sub h h' u, sub h' h u⟩

structure Dj_lim_cone_d (I : kpair_convention_l.Interpretation M) (α Q G q F Y P : M.Domain) : Prop where
  function : M.IsSetFunction I P
  domain : M.IsDomainOf I α P
  projection : ∀ i f c X S, Rd_entry_d i f P → Rd_entry_d i c Q → Smdl_d I c X S →
    M.IsSetInjectionFromTo I f X Y ∧ (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y)
  commute : ∀ i j f u v, It_map_d G i j f → Rd_entry_d i u P → Rd_entry_d j v P →
    ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z v → Rd_entry_d x z u
  cover : ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f

theorem dj_lim_cone_l (Z : M.Models ZF) {α L Q G A p H R q C S E Y F : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S) (iso : Wc_iso_d C E Y F) :
    ∃ P, Dj_lim_cone_d (kp_pair_l (ZF.modelsKP Z)) α Q G q F Y P ∧ Dj_lim_proj_d α q F P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, hq⟩ := it_model_family_l k h.model_function h.model_domain
  obtain_dep ⟨r, _, rread⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k lim.projection) (fn0_function_l k iso.function)
  have rep i x y : Dj_lim_rep_d q F i x y ↔ ∃ u, KPair_d M u i x ∧ Rd_entry_d u y r := by
    refine ⟨fun ⟨u, b, ux, ub, by'⟩ => ⟨u, ux, (rread u y).mpr ⟨(lim.projection.bound_l ub).1, b, ub, by'⟩⟩, ?_⟩
    rintro ⟨u, ux, uy⟩
    obtain_dep ⟨_, b, ub, by'⟩ := (rread u y).mp uy
    exact ⟨u, b, ux, ub, by'⟩
  have model i (hi : M.mem i α) : ∃ c X W, Rd_entry_d i c Q ∧ Smdl_d I c X W := by
    obtain_dep ⟨c, ic⟩ := (h.model_domain i).mp hi
    obtain_dep ⟨X, W, sm⟩ := h.models i c ic
    exact ⟨c, X, W, ic, sm⟩
  have stage i c X W (ic : Rd_entry_d i c Q) (sm : Smdl_d I c X W) :
      ∃ f, It_project_d r i f ∧ M.IsSetInjectionFromTo I f X Y ∧
        ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y := by
    obtain_dep ⟨f, inj, graph⟩ := dj_lim_project_l Z sys lim iso hq ic sm
    refine ⟨f, ⟨inj.1.1.1, fun x y => (graph x y).trans ?_⟩, inj, graph⟩
    refine ⟨fun hx => (rep i x y).mp hx.2, fun denote => ⟨?_, (rep i x y).mpr denote⟩⟩
    obtain_dep ⟨u, ux, uy⟩ := denote
    exact (ep_at_read_l hq ic sm.1).mp (sys.tags.at_l ((rread u y).mp uy).1 ux)
  have total i (hi : M.mem i α) : ∃ f, It_project_d r i f := by
    obtain_dep ⟨c, X, W, ic, sm⟩ := model i hi
    obtain_dep ⟨f, proj, _, _⟩ := stage i c X W ic sm
    exact ⟨f, proj⟩
  obtain_dep ⟨P, pf, pd, ps⟩ := it_projects_l Z total
  have read i f c X W (fi : Rd_entry_d i f P) (ic : Rd_entry_d i c Q) (sm : Smdl_d I c X W) :
      M.IsSetInjectionFromTo I f X Y ∧ (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y) := by
    obtain_dep ⟨g, proj, inj, graph⟩ := stage i c X W ic sm
    exact (proj.unique_l Z.1 ((ps i f).mp fi).2) ▸ ⟨inj, graph⟩
  refine ⟨P, ⟨pf, pd, read, ?_, ?_⟩, pf.1, pf.2, pd, ?_⟩
  · intro i j f u v hf iu jv x y z xy yz
    have hi := (pd i).mpr ⟨u, iu⟩
    have hj := (pd j).mpr ⟨v, jv⟩
    obtain_dep ⟨c, X, W, ic, sx⟩ := model i hi
    obtain_dep ⟨d, X', W', jd, sy⟩ := model j hj
    obtain ⟨hu, spec⟩ := read i u c X W iu ic sx
    obtain ⟨hv, next⟩ := read j v d X' W' jv jd sy
    have inj := (h.relation i j f c X W d X' W' hf ic jd sx sy).1
    obtain_dep ⟨z', _, xz'⟩ := hu.1.2.2 x (inj.1.input_mem_of_pairMember xy)
    have hy := inj.1.output_mem_of_pairMember xy
    have lift := dj_lim_rep_comp_l k sys lim hj hf xy ⟨d, X', W', jd, sy.1, hy⟩ ((spec x z').mp xz').2
    have eq := hv.1.1.2 y z' z ((next y z').mpr ⟨hy, lift⟩) yz
    exact eq ▸ xz'
  · intro y hy
    obtain_dep ⟨b, hb, by'⟩ := iso.onto y hy
    obtain_dep ⟨u, ub⟩ := (lim.range b).mp hb
    obtain_dep ⟨i, x, hi, ux, _⟩ := (sys.tags.nodes u).mp (lim.projection.bound_l ub).1
    obtain_dep ⟨f, fi⟩ := (pd i).mp hi
    exact ⟨i, f, x, fi, (((ps i f).mp fi).2.2 x y).mpr ((rep i x y).mp ⟨u, b, ux, ub, by'⟩)⟩
  · intro i f fi
    have pr := ((ps i f).mp fi).2
    exact ⟨pr.1, fun x y => (pr.2 x y).trans (rep i x y).symm⟩

theorem dj_limit_realize_l (Z : M.Models ZF) {α L Q G A p H R q C S E c : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S)
    (sm : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C S) (mem : Di_mem_d C S E) (ext : Wc_ext_d C E)
    (wf : Wf_rel_d C E) :
    ∃ Y F V d W P, Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y V W ∧
      Dj_lim_cone_d (kp_pair_l (ZF.modelsKP Z)) α Q G q F Y P ∧ Dj_lim_proj_d α q F P := by
  obtain_dep ⟨Y, F, V, d, W, iso, mark, pred, _⟩ := di_pred_collapse_l Z sm.2.1 mem ext wf
  obtain_dep ⟨P, cone, proj⟩ := dj_lim_cone_l Z h sys lim iso
  exact ⟨Y, F, V, d, W, P, iso, mark, pred, cone, proj⟩

end YesMetaZFC.SetTheory.InnerModel
