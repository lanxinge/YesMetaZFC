import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureAmenability

/-! # 一步超幂的相对超滤

在传递常值界上测试二择与向上封闭。交集见证在两步 rudimentary 扩张内，
故可连同输入的测度迹一起作有界传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Dj_local_ultra_d / dj_local_ultra_m (D B P Q) in M :=
  ⟪(∀ x ∈ P, (∀ t ∈ x, t ∈ D) ∧ (∃ t ∈ x, ⊤)) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∃ z ∈ Q, (∀ t ∈ z, t ∈ x) ∧ (∀ t ∈ z, t ∈ y)) ∧
    (∀ x ∈ P, ∀ y ∈ B, (∀ t ∈ y, t ∈ D) → (∀ t ∈ x, t ∈ y) → y ∈ P) ∧
    (∀ x ∈ B, ∀ y ∈ B, (∀ t ∈ x, t ∈ D) → (∀ t ∈ y, t ∈ D) →
      (∀ t ∈ D, t ∈ y ↔ t ∉ x) → x ∈ P ∨ y ∈ P)⟫

theorem dj_local_ultra_delta_l {n} (D B P Q : Term n) : (dj_local_ultra_m D B P Q).IsDelta0 := by
  unfold dj_local_ultra_m
  refine .conj ?_ (.conj ?_ (.conj ?_ ?_))
  · exact .forallMem _ (.conj (.forallMem _ (.mem _ _)) (.existsMem _ .truth))
  · exact .forallMem _ (.forallMem _ (.existsMem _ (.conj (.forallMem _ (.mem _ _)) (.forallMem _ (.mem _ _)))))
  · exact .forallMem _ (.forallMem _ (.imp (.forallMem _ (.mem _ _)) (.imp (.forallMem _ (.mem _ _)) (.mem _ _))))
  · exact .forallMem _ (.forallMem _ (.imp (.forallMem _ (.mem _ _)) (.imp (.forallMem _ (.mem _ _))
      (.imp (.forallMem _ (.iff (.mem _ _) (.neg (.mem _ _)))) (.disj (.mem _ _) (.mem _ _))))))

theorem dj_local_ultra_l (Z : M.Models ZF) {X D U B E L P Q : M.Domain}
    (hX : M.TransitiveSet X) (hB : M.mem B X) (hL : M.mem L X) (hU : Sf_ultra_d X D U)
    (he : Rd_step_d B E) (hl : Rd_step_d E L) (hp : Ra_cut_d U B P) (hq : Ra_cut_d U L Q) :
    Dj_local_ultra_d D B P Q := by
  refine ⟨fun x hx => ⟨hU.base.bounds x (hp.1 x hx).2,
    (hU.proper x (hp.1 x hx).2).imp fun t ht => ⟨ht, trivial⟩⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain_dep ⟨A, hA, ax, ay⟩ := hU.base.meet x y (hp.1 x hx).2 (hp.1 y hy).2
    let k := ZF.modelsKP Z
    obtain_dep ⟨b, hb⟩ := rd_fun_exists_l k .diff x y x
    have hxe := (he x).mpr (Or.inl (hp.1 x hx).1)
    have hbe := (he b).mpr (Or.inr ⟨.diff, x, y, x, (hp.1 x hx).1, (hp.1 y hy).1, (hp.1 x hx).1, hb⟩)
    obtain_dep ⟨z, hz⟩ := rd_fun_exists_l k .diff x b x
    have hzl := (hl z).mpr (Or.inr ⟨.diff, x, b, x, hxe, hbe, hxe, hz⟩)
    have eq t : M.mem t z ↔ M.mem t x ∧ M.mem t y := by
      classical
      have e : M.mem t b ↔ M.mem t x ∧ ¬ M.mem t y := hb t
      have l : M.mem t z ↔ M.mem t x ∧ ¬ M.mem t b := hz t
      rw [l, e]
      exact and_congr_right fun hx => ⟨fun hn => Classical.byContradiction fun ny => hn ⟨hx, ny⟩,
        fun hy hn => hn.2 hy⟩
    have zx : M.MemberSubset z x := fun t ht => ((eq t).mp ht).1
    have zd : M.MemberSubset z D := fun t ht => hU.base.bounds x (hp.1 x hx).2 t (zx t ht)
    exact ⟨z, hq.2 z hzl (hU.upward A z hA (hX L hL z hzl) zd (fun t ht => (eq t).mpr ⟨ax t ht, ay t ht⟩)),
      zx, fun t ht => ((eq t).mp ht).2⟩
  · intro x hx y hy yd xy
    exact hp.2 y hy (hU.upward x y (hp.1 x hx).2 (hX B hB y hy) yd xy)
  · intro x hx y hy xd yd comp
    have complement t : M.mem t y ↔ M.mem t D ∧ ¬ M.mem t x :=
      ⟨fun ht => ⟨yd t ht, (comp t (yd t ht)).mp ht⟩, fun ht => (comp t ht.1).mpr ht.2⟩
    exact (hU.decides x y (hX B hB x hx) xd (hX B hB y hy) complement).imp (hp.2 x hx) (hp.2 y hy)

section
variable (Z : M.Models ZF) {U a X D R c G p C T Y F V d : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (hd : Dj_real_const_d D p F D d)

include oa hX hD hU hG h hr hF pred hd

private theorem dj_real_local_ultra_l {n} (y : Fin n → M.Domain) (hy : ∀ i, M.mem (y i) Y) :
    ∃ W P₁ Q₁, Dj_local_ultra_d d W P₁ Q₁ ∧ (∀ i, M.mem (y i) W) ∧
      (∀ x, M.mem x W → (M.mem x V ↔ M.mem x P₁)) ∧ M.MemberSubset Q₁ V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := ja_value_closed_l K oa hX
  obtain_dep ⟨B, W, hB, tb, _, _, _, b, inside⟩ := dj_real_cofinal_l Z oa hX hD hU hG h hr hF y hy
  obtain_dep ⟨E, he⟩ := rd_step_exists_l k B
  have hE := rd_step_closed_l k cl.1 hB tb he
  obtain_dep ⟨L, hl⟩ := rd_step_exists_l k E
  have hL := rd_step_closed_l k cl.1 hE (rd_step_transitive_l Z.1 tb he) hl
  obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k U B
  obtain_dep ⟨Q, hq⟩ := ra_cut_exists_l k U L
  have hP := cl.2 B hB P hp
  have hQ := cl.2 L hL Q hq
  obtain_dep ⟨P₁, _, p'⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hP
  obtain_dep ⟨Q₁, _, q'⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hQ
  let ρ : Env M 4 := ⟨Fin.cases D (Fin.cases B (Fin.cases P (fun _ => Q))), fun _ => D⟩
  let η : Env M 4 := ⟨Fin.cases d (Fin.cases W (Fin.cases P₁ (fun _ => Q₁))), fun _ => d⟩
  have tr := dj_real_const_delta_l Z oa hX hD hU hG h hr hF
    (dj_local_ultra_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (dj_local_ultra_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ η
    (Fin.cases hD (Fin.cases hB (Fin.cases hP (fun _ => hQ))))
    (Fin.cases hd (Fin.cases b (Fin.cases p' (fun _ => q'))))
  have src := dj_local_ultra_l Z (ja_value_trans_l K hX) hB hL hU he hl hp hq
  refine ⟨W, P₁, Q₁, ?_, inside,
    fun x hx => dj_real_trace_l Z oa hX hD hU hG h hr hF pred b p' hp hx,
    dj_real_mark_sup_l Z oa hX hD hU hG h hr hF pred q' (fun x hx => (hq.1 x hx).2)⟩
  exact (dj_local_ultra_sat_l η _ _ _ _).mp (tr.mp ((dj_local_ultra_sat_l ρ _ _ _ _).mpr src))

/-- 商的传递像在其内部子集上仍带有实际的相对超滤。 -/
theorem dj_real_ultra_l : Sf_ultra_d Y d V := by
  have marked x (hx : M.mem x V) := ((pred x).mp hx).1
  have pool {n} (y : Fin n → M.Domain) (hy : ∀ i, M.mem (y i) Y) :=
    dj_real_local_ultra_l Z oa hX hD hU hG h hr hF pred hd y hy
  have single x (hx : M.mem x V) : M.MemberSubset x d ∧ ∃ t, M.mem t x := by
    obtain_dep ⟨_, _, _, spec, inside, trace, _⟩ := pool (fun _ : Fin 1 => x) (fun _ => marked x hx)
    have ⟨sub, ne⟩ := spec.1 x ((trace x (inside 0)).mp hx)
    exact ⟨sub, ne.imp fun _ ht => ht.1⟩
  have pair x y (hx : M.mem x Y) (hy : M.mem y Y) := pool (Fin.cases x (fun _ : Fin 1 => y)) (Fin.cases hx (fun _ => hy))
  refine ⟨⟨fun x hx => (single x hx).1, (dj_real_const_mark_l Z hU h.map hF pred hD hd).mpr hU.base.top, ?_⟩,
    fun x hx => (single x hx).2, ?_, ?_⟩
  · intro x y hx hy
    obtain_dep ⟨_, _, _, spec, inside, trace, sub⟩ := pair x y (marked x hx) (marked y hy)
    obtain_dep ⟨z, hz, zx, zy⟩ := spec.2.1 x ((trace x (inside 0)).mp hx) y ((trace y (inside 1)).mp hy)
    exact ⟨z, sub z hz, zx, zy⟩
  · intro x y hx hy yd xy
    obtain_dep ⟨_, _, _, spec, inside, trace, _⟩ := pair x y (marked x hx) hy
    exact (trace y (inside 1)).mpr (spec.2.2.1 x ((trace x (inside 0)).mp hx) y (inside 1) yd xy)
  · intro x y hx xd hy comp
    obtain_dep ⟨_, _, _, spec, inside, trace, _⟩ := pair x y hx hy
    exact (spec.2.2.2 x (inside 0) y (inside 1) xd (fun t ht => ((comp t).mp ht).1)
      (fun t ht => (comp t).trans (and_iff_right ht))).imp (trace x (inside 0)).mpr (trace y (inside 1)).mpr

end
end YesMetaZFC.SetTheory.InnerModel
