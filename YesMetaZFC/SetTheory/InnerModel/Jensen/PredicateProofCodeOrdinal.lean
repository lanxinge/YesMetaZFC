import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 由有限序数参数统一恢复相对层元素

存在量词只选择原层内的两个界和谓词迹。有界矩阵核验同一构造规则列、
序数叶表与实际推导。对原层的所有元素使用同一个内部 Σ₁ 公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

noncomputable def pr_si_name_m : Formula 1 2 :=
  .existsE (.existsE (.existsE (.conj (pr_cut_m (.bound 2) .newest)
    (pr_base_m (ra_si_name_m .newest (.bound 2) (.bound 1) (.bound 4) (.bound 3))))))

theorem pr_si_name_closed_l : pr_si_name_m.FreeClosed := by
  exact ⟨pr_cut_closed_l _ _ rfl rfl,
    pr_base_closed_l _ (ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)⟩

theorem pr_si_name_sigma1_l : Pr_sigma1_d pr_si_name_m :=
  .existsE (.existsE (.existsE (.bounded (.conj (.cut ..) (.pure (ra_si_name_delta_l ..))))))

theorem pr_si_name_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {e C A R : M.Domain} (hs : Spred_d I e C A R) (tr : M.TransitiveSet C) (cl : Ra_closed_d A C)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
    Formula.satisfies ρ pr_si_name_m ↔ ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧
      Ra_si_name_d A T W (ρ.bound 1).val (ρ.bound 0).val := by
  let k := ZF.modelsKP Z
  have body (T W D : {u // M.mem u C}) :
      Formula.satisfies (((ρ.push T).push W).push D)
        (.conj (pr_cut_m (.bound 2) .newest)
          (pr_base_m (ra_si_name_m .newest (.bound 2) (.bound 1) (.bound 4) (.bound 3)))) ↔
      Ra_cut_d A T.val D.val ∧ Ra_si_name_d D.val T.val W.val (ρ.bound 1).val (ρ.bound 0).val := by
    rw [Formula.satisfies_conj_iff, pr_cut_term_sat_l I k hs tr,
      pr_base_sat_l I k hs tr _ _ (ra_si_name_delta_l ..), ra_si_name_sat_l k]
    rfl
  simp only [pr_si_name_m, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨T, W, D, h⟩
    obtain ⟨cut, name⟩ := (body T W D).mp h
    exact ⟨T.val, T.property, W.val, W.property,
      name.congr_l Z (fun u hu => ((ra_cut_iff_l.mp cut) u).trans (and_iff_right hu))⟩
  · rintro ⟨T, hT, W, hW, name⟩
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k A T
    have hD := cl.2 T hT D cut
    exact ⟨⟨T, hT⟩, ⟨W, hW⟩, ⟨D, hD⟩, (body _ _ _).mpr ⟨cut,
      name.congr_l Z (fun u hu => (((ra_cut_iff_l.mp cut) u).trans (and_iff_right hu)).symm)⟩⟩

/-- 两个局部核验界已经在图的定义域内时，序数名字的取值沿有界初等图搬运。 -/
theorem Spred_s0map_d.si_name_l (Z : M.Models ZF)
    {c d X A R Y B S j T T' W W' p p' x x' : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Ra_closed_d A X)
    (tt : Rd_entry_d T T' j) (ww : Rd_entry_d W W' j) (pp : Rd_entry_d p p' j) (xx : Rd_entry_d x x' j) :
    Ra_si_name_d A T W p x ↔ Ra_si_name_d B T' W' p' x' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, hd⟩ := ra_cut_exists_l k A T
  obtain_dep ⟨E, _, de⟩ := f.inject.1.2.2 D (cl.2 T (f.inject.1.input_mem_of_pairMember tt) D hd)
  have he := (f.cut_l I k sx sy tx ty tt de).mp hd
  let η (D T W p x : M.Domain) : Env M 5 := ⟨fun i => [D,T,W,p,x].get i, fun _ => x⟩
  let φ := ra_si_name_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have read D T W p x : Formula.satisfies (η D T W p x) φ ↔ Ra_si_name_d D T W p x := by
    dsimp only [φ]
    rw [ra_si_name_sat_l k]
    rfl
  have test := f.base_l I k sx sy tx ty (p := φ) (ra_si_name_delta_l ..)
    (ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) (η D T W p x) (η E T' W' p' x')
    (Fin.cases de (Fin.cases tt (Fin.cases ww (Fin.cases pp (Fin.cases xx (fun i => i.elim0))))))
  have change_cut {A D T W p x : M.Domain} (h : Ra_cut_d A T D) :
      Ra_si_name_d A T W p x ↔ Ra_si_name_d D T W p x := by
    have same u (hu : M.mem u T) := (ra_cut_iff_l.mp h u).trans (and_iff_right hu)
    exact ⟨fun h => h.congr_l Z (fun u hu => (same u hu).symm), fun h => h.congr_l Z same⟩
  exact (change_cut hd).trans ((read D T W p x).symm.trans
    (test.trans ((read E T' W' p' x').trans (change_cut he).symm)))

/-- 序数参数求值进入原内部 Σ₁ 语法，变量零是值，变量一是参数集。 -/
theorem pr_si_name_internal_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ a n F r u v, Ss1_formula_d I ω a n F r ∧ Num_d 0 u ∧ Num_d 1 v ∧
      ∀ {e C A R f p x}, Spred_d I e C A R → M.TransitiveSet C → Ra_closed_d A C →
        M.IsSetFunctionFromTo I f ω C → M.PairMember I v p f → M.PairMember I u x f →
        (Satisfies_d I ω e a f ↔ ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧ Ra_si_name_d A T W p x) := by
  obtain_dep ⟨a, n, F, r, v, ha, hv, hc⟩ := pr_s1_code_l I Z hw pr_si_name_sigma1_l pr_si_name_closed_l
  refine ⟨a, n, F, r, v 0, v 1, ha, hv 0, hv 1, fun {e C A R f p x} hs tr cl hf hp hx => ?_⟩
  let y : {z // M.mem z C} := ⟨x, hf.output_mem_of_pairMember hx⟩
  let q : {z // M.mem z C} := ⟨p, hf.output_mem_of_pairMember hp⟩
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 := ⟨Fin.cases y (fun _ => q), fun _ => y⟩
  have par : ∀ i, M.PairMember I (v i) (ρ.bound i).val f := Fin.cases hx (Fin.cases hp (fun i => Fin.elim0 i))
  exact (hc.sat_l I Z ha.1 hs tr hf ρ par).trans (pr_si_name_sat_l I Z hs tr cl ρ)

/-- 在同一个相对 Jensen 层中，任意元素都由有限序数集唯一 Σ₁ 定义。 -/
theorem ja_si_name_concrete_l (Z : M.Models ZF) {ω A B α C e R x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hx : M.mem x C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C B R)
    (same : ∀ u, M.mem u C → (M.mem u A ↔ M.mem u B)) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ p, M.mem p C ∧ Finite_d I ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
        (ρ.bound 1).val = p → (Formula.satisfies ρ pr_si_name_m ↔ (ρ.bound 0).val = x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have closed := ja_value_closed_l K oa hC
  have cl : Ra_closed_d B C := ⟨closed.1, fun u hu y hy => closed.2 u hu y (ra_cut_iff_l.mpr (fun v =>
    ((ra_cut_iff_l.mp hy) v).trans (and_congr_right fun h => (same v (tr u hu v h)).symm)))⟩
  obtain_dep ⟨p, hp, fin, ord, T, hT, W, hW, name⟩ := ra_si_name_cover_l Z hw oa hC hx
  have cert := name.congr_l Z (fun u hu => same u (tr T hT u hu))
  refine ⟨p, hp, fin, ord, fun ρ eq => (pr_si_name_sat_l I Z hs tr cl ρ).trans ?_⟩
  rw [eq]
  exact ⟨fun ⟨U, _, V, _, h⟩ => ra_si_name_unique_l Z hw h cert,
    fun he => ⟨T, hT, W, hW, he.symm ▸ cert⟩⟩

end YesMetaZFC.SetTheory.InnerModel
