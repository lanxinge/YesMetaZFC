import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePredicate
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! # 单步坍塌后的有界真值与常值图

同一坍塌图搬运代表、常值和测度。任意有限组像参数都有共同的传递
常值界，可在像内执行需要有界值域的构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Dj_real_rep_d / dj_real_rep_m (p F f y) in M :=
  ⟪∃ B, rd_entry0_sat_l(f, B, p) ∧ rd_entry0_sat_l(B, y, F)⟫

set_predicate Dj_real_const_d / dj_real_const_m (D p F x y) in M :=
  ⟪∃ B, Dj_const_class_d(D, p, x, B) ∧ rd_entry0_sat_l(B, y, F)⟫

theorem dj_real_const_exists_l (Z : M.Models ZF) {D X U G p C T Y F x : M.Domain}
    (cl : Rd_closed_d X) (hD : M.mem D X)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C)
    (hF : Wc_iso_d C T Y F) (hx : M.mem x X) :
    ∃ v, M.mem v Y ∧ Dj_real_const_d D p F x v := by
  obtain_dep ⟨B, hB, mark⟩ := dj_const_class_exists_l Z cl hD hG h hx
  obtain_dep ⟨v, hv, h⟩ := hF.function.2.1 B hB
  exact ⟨v, hv, B, mark, h⟩

theorem dj_real_const_graph_l (Z : M.Models ZF) {D X U G p C T Y F : M.Domain}
    (cl : Rd_closed_d X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C) (hF : Wc_iso_d C T Y F) :
    ∃ j, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_real_const_d D p F x y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨j, hj, spec⟩ := dj_const_graph_l Z cl hD hU hG h
  let bij := hF.bijection_l k
  obtain_dep ⟨g, hg, read⟩ := ZF.exists_compositionFunction Z (kp_pair_l k) hj.1 bij.1.1
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · intro x y z hx hy
    obtain_dep ⟨_, B, hx, hb⟩ := (read x z).mp hx
    obtain_dep ⟨_, E, hy, he⟩ := (read y z).mp hy
    have eq := bij.1.2 B E z hb he
    exact hj.2 x y B hx (eq.symm ▸ hy)
  · intro x y
    refine (read x y).trans (and_congr_right fun hx => exists_congr fun B => ?_)
    exact and_congr ((spec x B).trans (and_iff_right hx)) Iff.rfl

/-- 同一坍塌图把商内的原公式真值变为传递像内的真值。 -/
theorem dj_collapse_delta_l (Z : M.Models ZF) {D X U R c G p C T Y F : M.Domain}
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T) (hF : Wc_iso_d C T Y F)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (ρ : Env (Dj_quotient_l Z h) n) (η : Env M n)
    (link : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) F) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain_dep ⟨q, hq⟩ := h.code.2.1
  obtain_dep ⟨y, hy, _⟩ := hF.function.2.1 q hq
  obtain_dep ⟨d, S, hdY, read⟩ := smdl_membership_l I Z ⟨y, hy⟩
  have ny : Smem_d I d Y S := ⟨hdY, read⟩
  have iso := smap_of_iso_l I Z hw h.code hdY (hF.bijection_l k) (fun a b v w ha hb => by
    have av := hF.function.bound_l ha
    have bw := hF.function.bound_l hb
    exact (hF.member a av.1 b bw.1 v av.2 w bw.2 ha hb).trans ((read v w).trans
      ((and_iff_right av.2).trans (and_iff_right bw.2))).symm)
  let η' : Env (smdl_structure_l I (R := S) hdY.2.1) n :=
    ⟨fun i => ⟨η.bound i, (hF.function.bound_l (link i)).2⟩, fun _ => ⟨y, hy⟩⟩
  exact (smap_source_l I Z hw h.code hdY iso φ hc ρ η' link).trans
    ((smem_delta_image_l I ny hF.transitive hd η').trans (Formula.closed_env_l φ hc rfl))

theorem dj_realized_los_l (Z : M.Models ZF) {U a X D R c G p C T Y F : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (f : Fin n → M.Domain) (η : Env M n) (rep : ∀ i, Dj_real_rep_d p F (f i) (η.bound i)) :
    Formula.satisfies η φ ↔ Dj_holds_d U f φ := by
  obtain_dep ⟨q, hq⟩ := h.code.2.1
  let ρ : Env (Dj_quotient_l Z h) n :=
    ⟨fun i => ⟨Classical.choose (rep i), (hF.function.bound_l (Classical.choose_spec (rep i)).2).1⟩,
      fun _ => ⟨q, hq⟩⟩
  exact (dj_collapse_delta_l Z h hF hd hc ρ η (fun i => (Classical.choose_spec (rep i)).2)).symm.trans
    (dj_los_delta_l Z oa hX hD hU hG h hr hd hc f ρ (fun i => (Classical.choose_spec (rep i)).1))

theorem dj_real_const_delta_l (Z : M.Models ZF) {U a X D R c G p C T Y F : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (ρ η : Env M n) (hx : ∀ i, M.mem (ρ.bound i) X)
    (rep : ∀ i, Dj_real_const_d D p F (ρ.bound i) (η.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨q, hq⟩ := h.code.2.1
  let ξ : Env (rt_model_l X ⟨⟨D, hD⟩⟩) n := ⟨fun i => ⟨ρ.bound i, hx i⟩, fun _ => ⟨D, hD⟩⟩
  let τ : Env (Dj_quotient_l Z h) n :=
    ⟨fun i => ⟨Classical.choose (rep i), (hF.function.bound_l (Classical.choose_spec (rep i)).2).1⟩,
      fun _ => ⟨q, hq⟩⟩
  obtain_dep ⟨j, _, graph⟩ := dj_const_graph_l Z (ja_value_closed_l K oa hX).1 hD hU hG h.map
  have link i : Rd_entry_d (ξ.bound i).val (τ.bound i).val j :=
    (graph _ _).mpr ⟨hx i, (Classical.choose_spec (rep i)).1⟩
  have abs := rt_model_delta_l (ja_value_trans_l K hX) ⟨⟨D, hD⟩⟩ hd ξ
  have same : Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l Subtype.val ξ) φ :=
    Formula.closed_env_l φ hc (funext (fun _ => rfl))
  exact same.trans (abs.symm.trans
    ((dj_const_delta_l Z oa hX hD hU hG h hr graph hd hc ξ τ link).trans
      (dj_collapse_delta_l Z h hF hd hc τ η (fun i => (Classical.choose_spec (rep i)).2))))

theorem dj_real_ordinal_l (Z : M.Models ZF) {U a X D R c G p C T Y F x y : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (hx : M.mem x X) (rep : Dj_real_const_d D p F x y) : M.IsOrdinal x ↔ M.IsOrdinal y := by
  let k := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  let η : Env M 1 := ⟨fun _ => y, fun _ => y⟩
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF (KP.ord0_delta_l (.bound 0))
    (KP.ord0_m_freeClosed _ rfl) ρ η (fun _ => hx) (fun _ => rep)
  exact (KP.ord0_sat_l k ρ (.bound 0)).symm.trans (tr.trans (KP.ord0_sat_l k η (.bound 0)))

theorem dj_real_rep_exists_l (Z : M.Models ZF) {D X U G p C T Y F y : M.Domain}
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C)
    (hF : Wc_iso_d C T Y F) (hy : M.mem y Y) : ∃ f, M.mem f G ∧ Dj_real_rep_d p F f y := by
  obtain_dep ⟨B, hB, hb⟩ := hF.onto y hy
  obtain_dep ⟨f, hf⟩ := (h.range B).mp hB
  exact ⟨f, h.projection.input_mem_of_pairMember hf, B, hf, hb⟩

theorem dj_real_mem_const_l (Z : M.Models ZF) {U a X D R c G p C T Y F y B W f : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (rep : Dj_real_rep_d p F f y) (hw : Dj_real_const_d D p F B W) :
    M.mem y W ↔ Dj_large_d U (fun i => ∃ v, M.mem v B ∧ Rd_entry_d i v f) := by
  obtain_dep ⟨r, hrF, hrY⟩ := rep
  obtain_dep ⟨s, ⟨g, hg, val⟩, hsY⟩ := hw
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => W), fun _ => y⟩
  let Fg : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  have hx : Formula.satisfies ρ φ ↔ M.mem y W := Formula.satisfies_mem_iff ..
  have re : ∀ j, Dj_real_rep_d p F (Fg j) (ρ.bound j) := Fin.cases ⟨r, hrF, hrY⟩ (fun _ => ⟨s, hg, hsY⟩)
  have dc : φ.FreeClosed := ⟨rfl, rfl⟩
  refine hx.symm.trans ((dj_realized_los_l Z oa hX hD hU hG h hr hF (.mem _ _) dc Fg ρ re).trans ?_)
  have fg := h.map.functions g (h.map.projection.input_mem_of_pairMember hg)
  apply dj_large_congr_l hU.base
  intro i hi
  refine ⟨?_, fun ⟨v, hv, h⟩ => ⟨Fin.cases v (fun _ => B), Fin.cases h (fun _ => val i hi), ?_⟩⟩
  · rintro ⟨e, he, test⟩
    have hgi := he 1
    have eq := fg.2.2 i hi (e 1) (fg.bound_l hgi).2 B (fg.bound_l (val i hi)).2 hgi (val i hi)
    exact ⟨e 0, eq ▸ (Formula.satisfies_mem_iff ..).mp test, he 0⟩
  · exact (Formula.satisfies_mem_iff ..).mpr hv

/-- 任意有限组传递像参数都有一个共同的传递常值界。 -/
theorem dj_real_cofinal_l (Z : M.Models ZF) {U a X D R c G p C T Y F : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    {n} (y : Fin n → M.Domain) (hy : ∀ i, M.mem (y i) Y) :
    ∃ B W, M.mem B X ∧ M.TransitiveSet B ∧ M.mem D B ∧ M.mem W Y ∧ M.TransitiveSet W ∧
      Dj_real_const_d D p F B W ∧ ∀ i, M.mem (y i) W := by
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hX).1
  have ex i := dj_real_rep_exists_l Z h.map hF (hy i)
  let f : Fin n → M.Domain := fun i => Classical.choose (ex i)
  have data i := Classical.choose_spec (ex i)
  obtain_dep ⟨B, hB, tb, hDB, _, inside⟩ := dj_coord_enclosure_l Z oa hX hD f (fun i => ((hG (f i)).mp (data i).1).1)
  obtain_dep ⟨W, hW, mark⟩ := dj_real_const_exists_l Z cl hD hG h.map hF hB
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF (Formula.isTransitive_delta0 _)
    (Formula.isTransitive_freeClosed (.newest : Term 1) rfl)
    (⟨fun _ => B, fun _ => B⟩ : Env M 1) ⟨fun _ => W, fun _ => W⟩
    (fun _ => hB) (fun _ => mark)
  have tw : M.TransitiveSet W := (Formula.satisfies_isTransitive_iff ..).mp (tr.mp
    ((Formula.satisfies_isTransitive_iff ..).mpr tb))
  refine ⟨B, W, hB, tb, hDB, hW, tw, mark, fun i => ?_⟩
  apply (dj_real_mem_const_l Z oa hX hD hU hG h hr hF (data i).2 mark).mpr
  refine ⟨D, hU.base.top, fun j hj => ?_⟩
  obtain_dep ⟨v, _, hv⟩ := ((hG (f i)).mp (data i).1).2.2.1 j hj
  exact ⟨v, inside j v i hv, hv⟩

end YesMetaZFC.SetTheory.InnerModel
