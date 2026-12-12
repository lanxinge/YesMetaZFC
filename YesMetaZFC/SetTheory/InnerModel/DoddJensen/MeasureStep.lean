import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 单测度 Jensen 层的一步超幂

测度的定义域是原层中的 κ 子集。商只使用原层实际含有的函数图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Dj_raw_d / dj_raw_m (D X U R c G p C T) in M using hE :=
  ⟪(∃ r, Smdl0_d(r, X, R)) ∧
    (∀ x y, rd_entry0_sat_l(x, y, R) ↔ x ∈ X ∧ y ∈ X ∧ x ∈ y) ∧
    (∀ f, f ∈ G ↔ f ∈ X ∧ Fn0_d(D, X, f)) ∧ Rp_model0_d(D, X, U, R, c, G, p, C, T)⟫

/-- 实际商关系由代表元的逐点隶属读取。 -/
theorem dj_ultrapower_l (Z : M.Models ZF) {U a X D : M.Domain} (oa : M.IsOrdinal a)
    (h : Ja_value_d U a X) (hD : M.mem D X) (hU : Base_d D U) :
    ∃ R G c p C T, Dj_raw_d D X U R c G p C T := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨r, R, sr, hr⟩ := smdl_membership_l I Z ⟨D, hD⟩
  obtain_dep ⟨f, hf, hF⟩ := source_function_l k (ja_value_closed_l K oa h).1 hD
  obtain_dep ⟨G, c, p, C, T, hG, hm⟩ := rp_family_model_l I Z hU hf hF R
  exact ⟨R, G, c, p, C, T, ⟨r, (smdl0_iff_l k).mpr sr⟩, hr, hG, (rp_model0_iff_l k).mpr hm⟩

/-- 代表族、商投影和结构码均由源层及原测度唯一确定。 -/
theorem Dj_raw_d.unique_l (k : M.Models KP) {D X U R c G p C T R' c' G' p' C' T' : M.Domain}
    (a : Dj_raw_d D X U R c G p C T) (b : Dj_raw_d D X U R' c' G' p' C' T') :
    R = R' ∧ G = G' ∧ c = c' ∧ p = p' ∧ C = C' ∧ T = T' := by
  obtain_dep ⟨r, sr⟩ := a.1
  obtain_dep ⟨r', sr'⟩ := b.1
  have eR : R = R' := ((smdl0_iff_l k).mp sr).2.2.1.eq_of_pairMember_iff k.1
    ((smdl0_iff_l k).mp sr').2.2.1 (fun x y => (a.2.1 x y).trans (b.2.1 x y).symm)
  have eG : G = G' := k.1.eq_of_same_members _ _ fun f => (a.2.2.1 f).trans (b.2.2.1 f).symm
  subst R' G'
  have u := (rp_model0_iff_l k).mp a.2.2.2
  have v := (rp_model0_iff_l k).mp b.2.2.2
  have ec := u.unique_l (kp_pair_l k) k.1 v
  have es := smdl_unique_l (kp_pair_l k) u.code (ec.symm ▸ v.code)
  have ep := u.map.projection.1.1.eq_of_pairMember_iff k.1 v.map.projection.1.1
    (fun f B => (u.map.classes f B).trans (v.map.classes f B).symm)
  exact ⟨rfl, rfl, ec, ep, es.1, es.2⟩

/-- 常值代表的商类由实际商投影读取。 -/
set_predicate Dj_const_class_d / dj_const_class_m (D p x B) in M :=
  ⟪∃ f, rd_entry0_sat_l(f, B, p) ∧ ∀ i ∈ D, rd_entry0_sat_l(i, x, f)⟫

theorem dj_const_class_exists_l (Z : M.Models ZF) {D X U G p C x : M.Domain}
    (c : Rd_closed_d X) (hD : M.mem D X)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) D X U G p C) (hx : M.mem x X) :
    ∃ B, M.mem B C ∧ Dj_const_class_d D p x B := by
  obtain_dep ⟨f, hf, hn, read⟩ := source_constant_l (ZF.modelsKP Z) c hD hx
  obtain_dep ⟨B, hB, hp⟩ := h.projection.2.2 f ((hG f).mpr ⟨hf, hn⟩)
  exact ⟨B, hB, f, hp, fun i hi => (read i x).mpr ⟨hi, rfl⟩⟩

theorem dj_const_member_l (Z : M.Models ZF) {D X U R c G p C T f B E x : M.Domain}
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hU : Base_d D U) (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hx : M.mem x X) (hb : Dj_const_class_d D p x B) (hf : Rd_entry_d f E p) :
    Rd_entry_d B E T ↔ ∃ A, M.mem A U ∧ ∀ i, M.mem i A → ∃ z, Rd_entry_d i z f ∧ M.mem x z := by
  obtain_dep ⟨g, hg, hgx⟩ := hb
  have fn := h.map.functions g (h.map.projection.input_mem_of_pairMember hg)
  refine (h.relation g f B E hg hf).trans (exists_congr fun A => and_congr_right fun hA => ?_)
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have hix := hgx i (hU.bounds A hA i hi)
  constructor
  · rintro ⟨y, hy, z, _, hiy, hiz, hyz⟩
    have e := fn.2.2 i (fn.bound_l hix).1 y hy x hx hiy hix
    exact ⟨z, hiz, e ▸ ((hr y z).mp hyz).2.2⟩
  · rintro ⟨z, hiz, hxz⟩
    have hz := (h.map.functions f (h.map.projection.input_mem_of_pairMember hf)).bound_l hiz
    exact ⟨x, hx, z, hz.2, hix, hiz, (hr x z).mpr ⟨hx, hz.2, hxz⟩⟩

/-- 传递像与常值像的交集从代表函数的测度纤维恢复为原层中的集合。 -/
theorem dj_collapsed_trace_l (Z : M.Models ZF) {U a X D R c G p C T Y F E f B b : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hE : M.mem E X)
    (hP : Sf_ultra_d X D U)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hF : Wc_iso_d C T Y F) (hf : Rd_entry_d f B p) (hb : Rd_entry_d B b F) :
    ∃ A, M.mem A X ∧ ∀ y, M.mem y A ↔ M.mem y E ∧
      ∃ J z, Dj_const_class_d D p y J ∧ Rd_entry_d J z F ∧ M.mem z b := by
  let K := ZF.models_kpi_l Z
  let tx := ja_value_trans_l K hX
  obtain_dep ⟨A, hA, ha, fibers⟩ := ja_member_fibers_l Z oa hX hD hE
    ((hG f).mp (h.map.projection.input_mem_of_pairMember hf)).1
  refine ⟨A, hA, fun y => (ha y).trans (and_congr_right fun hy => ?_)⟩
  have hyX := tx E hE y hy
  have read J z (hj : Dj_const_class_d D p y J) (hjz : Rd_entry_d J z F) :
      M.mem z b ↔ ∃ V, M.mem V U ∧ ∀ i, M.mem i V → ∃ w, Rd_entry_d i w f ∧ M.mem y w :=
    (hF.member J (hF.function.bound_l hjz).1 B (hF.function.bound_l hb).1
      z (hF.function.bound_l hjz).2 b (hF.function.bound_l hb).2 hjz hb).symm.trans
        (dj_const_member_l Z hr hP.base h hyX hj hf)
  constructor
  · rintro ⟨V, hv, spec⟩
    obtain_dep ⟨J, hJ, hj⟩ := dj_const_class_exists_l Z (ja_value_closed_l K oa hX).1 hD hG h.map hyX
    obtain_dep ⟨z, _, hz⟩ := hF.function.2.1 J hJ
    exact ⟨J, z, hj, hz, (read J z hj hz).mpr ⟨V, hv, fun i hi => ((spec i).mp hi).2⟩⟩
  · rintro ⟨J, z, hj, hz, hzb⟩
    obtain_dep ⟨V, hv, spec⟩ := (read J z hj hz).mp hzb
    obtain_dep ⟨S, hS, hs⟩ := fibers y hy
    have hSU := hP.upward V S hv hS (fun i hi => ((hs i).mp hi).1)
      (fun i hi => (hs i).mpr ⟨hP.base.bounds V hv i hi, spec i hi⟩)
    exact ⟨S, hSU, hs⟩

end YesMetaZFC.SetTheory.InnerModel
