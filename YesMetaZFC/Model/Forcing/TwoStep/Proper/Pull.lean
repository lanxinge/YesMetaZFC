import YesMetaZFC.Model.Forcing.Proper.Hereditary.Atomic
import YesMetaZFC.Model.Forcing.Proper.Elementary.Inverse
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Density
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Decision
/-! # 二步成员判定集的内部初等闭包

每个条件或者已迫使第二坐标属于指定名称，或者以下再无这样的条件。
原子力迫在 H(χ) 中的绝对性保证这张精确判定集属于同一个 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Step_dec_d[M] / step_dec_m (B R z C S F D) in M :=
  ⟪D ⊆ C ∧ (∀ x ∈ C, x ∈ D ↔ step_hits_sat_l(B, R, z, F, x) ∨ (∀ y, below_sat_l(C, S, C, y, x) →
    ¬ step_hits_sat_l(B, R, z, F, y)))⟫


theorem step_dec_exists_l (hZF : M.Models ZF) (B R z C S F : M.Domain) :
    ∃ D, Step_dec_d M B R z C S F D := by
  obtain_dep ⟨n, φ, ρ, hφ⟩ := defined_decide_l M hZF.1 (step_hits_defined_l M hZF.1 B R z F) C S C
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ C
  exact ⟨D, fun x hx => ((hD x).mp hx).1, fun x hx => (hD x).trans ((and_iff_right hx).trans (hφ x))⟩

theorem step_dec_dense_l {B R z C S F D} (L : Cond_order_d M C S C) (hC : ¬ M.mem C C)
    (hD : Step_dec_d M B R z C S F D) : Dense_set_d M C S C D := by
  classical
  refine ⟨fun x hx => ⟨hD.1 x hx, fun he => hC (he ▸ hD.1 x hx)⟩,
    fun x hx hn => ?_⟩
  by_cases he : ∃ y, Below_d M C S C y x ∧ Step_hits_d M B R z F y
  · obtain_dep ⟨y, hy, hh⟩ := he
    exact ⟨y, hy, (hD.2 y hy.1).mpr (Or.inl hh)⟩
  · exact ⟨x, below_refl_l L hx hn, (hD.2 x hx).mpr (Or.inr (fun y hy hh => he ⟨y, hy, hh⟩))⟩

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H c J : M.Domain} (hω : M.IsOmega ω)
  (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
  (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
  (hM : Smdl_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c H J)
  (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
local_alias "L" => smdl_structure_l I (R := J) (And.left (And.right hM))
local_alias "htr" => ZF.h_transitive_l I hZF hH
include hω hχ hωχ hH hJ

theorem smem_step_hits_l (B R z F x : (L).Domain) (hF : Name_d M B.val F.val)
    (hn : ∀ p s, KPair_d M x.val p s → Name_d M B.val s) :
    Step_hits_d L B R z F x ↔ Step_hits_d M B.val R.val z.val F.val x.val := by
  constructor
  · rintro ⟨p, s, hx, hf⟩
    have hx' := (smem_kpair_l I hM hJ htr x p s).mp hx
    exact ⟨p.val, s.val, hx', (smem_mem_force_l hZFC hω hχ.isLimitOrdinal hωχ hH hM hJ B R z p s F (hn _ _ hx') hF).mp hf⟩
  · rintro ⟨p, s, hx, hf⟩
    have hc := trans_kpair_l htr x.property hx
    let p' : (L).Domain := ⟨p, hc.1⟩
    let s' : (L).Domain := ⟨s, hc.2⟩
    exact ⟨p', s', (smem_kpair_l I hM hJ htr x p' s').mpr hx,
      (smem_mem_force_l hZFC hω hχ.isLimitOrdinal hωχ hH hM hJ B R z p' s' F (hn _ _ hx) hF).mpr hf⟩

theorem smem_step_dec_l (B R z C S F D : (L).Domain) (hF : Name_d M B.val F.val)
    (hn : ∀ x, M.mem x C.val → ∀ p s, KPair_d M x p s → Name_d M B.val s) :
    Step_dec_d L B R z C S F D ↔ Step_dec_d M B.val R.val z.val C.val S.val F.val D.val := by
  have hits (x : (L).Domain) (hx : M.mem x.val C.val) :=
    smem_step_hits_l hZFC hω hχ hωχ hH hM hJ B R z F x hF (hn _ hx)
  have neg (x : (L).Domain) : Neg_d L C S C (Step_hits_d L B R z F) x ↔
      Neg_d M C.val S.val C.val (Step_hits_d M B.val R.val z.val F.val) x.val := by
    constructor
    · intro h y hy hh
      let y' : (L).Domain := ⟨y, htr C.val C.property y hy.1⟩
      exact h y' ((smem_below_l I hM hJ htr C S C y' x).mpr hy) ((hits y' hy.1).mpr hh)
    · intro h y hy hh
      have hy' := (smem_below_l I hM hJ htr C S C y x).mp hy
      exact h y.val hy' ((hits y hy'.1).mp hh)
  constructor
  · rintro ⟨hD, hd⟩
    refine ⟨(smem_subset_l I hM hJ htr D C).mp hD, fun x hx => ?_⟩
    let x' : (L).Domain := ⟨x, htr C.val C.property x hx⟩
    exact (smem_member_l I hM hJ x' D).symm.trans
      ((hd x' ((smem_member_l I hM hJ x' C).mpr hx)).trans (or_congr (hits x' hx) (neg x')))
  · rintro ⟨hD, hd⟩
    refine ⟨(smem_subset_l I hM hJ htr D C).mpr hD, fun x hx => ?_⟩
    have hx' := (smem_member_l I hM hJ x C).mp hx
    exact (smem_member_l I hM hJ x D).trans ((hd x.val hx').trans (or_congr (hits x hx') (neg x)).symm)

omit hM in
theorem selem_step_dec_l {d N K B R z b A T W C S F}
    (hSub : Ssub_d I c d H J N K) (he : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hC : M.mem C N) (hS : M.mem S N) (hF : M.mem F N)
    (h : Two_step_d M B R z b A T W C S) (hn : Name_d M B F) : ∃ D, M.mem D N ∧ Step_dec_d M B R z C S F D := by
  let X := smdl_structure_l I (R := J) hSub.source.2.1
  let Y := smdl_structure_l I (R := K) hSub.target.2.1
  let ρ : Env X 6 := (((((⟨fun _ => ⟨B, hSub.subset B hB⟩, fun _ => ⟨B, hSub.subset B hB⟩⟩ : Env X 1).push
    ⟨R, hSub.subset R hR⟩).push ⟨z, hSub.subset z hz⟩).push ⟨C, hSub.subset C hC⟩).push
    ⟨S, hSub.subset S hS⟩).push ⟨F, hSub.subset F hF⟩
  let η : Env Y 6 := (((((⟨fun _ => ⟨B, hB⟩, fun _ => ⟨B, hB⟩⟩ : Env Y 1).push
    ⟨R, hR⟩).push ⟨z, hz⟩).push ⟨C, hC⟩).push ⟨S, hS⟩).push ⟨F, hF⟩
  let φ : UnarySchema 6 := { code := closedₛ step_dec_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ (D : X.Domain) : φ.denote ρ D ↔ Step_dec_d M B R z C S F D.val := by
    apply (UnarySchema.read_open _ _ ρ D).trans
    exact (step_dec_sat_l (smem_ext_l I hSub.source hJ htr hZF.1) _ _ _ _ _ _ _ _).trans
      (smem_step_dec_l hZFC hω hχ hωχ hH hSub.source hJ _ _ _ _ _ _ D hn
        (fun x hx p s hxp => ⟨W, ((two_step_mem_l h hxp).mp hx).1, h.closed⟩))
  obtain_dep ⟨D, hD⟩ := step_dec_exists_l hZF B R z C S F
  have hDH := ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH (hSub.subset C hC) D hD.1
  obtain_dep ⟨D', hD'⟩ := selem_witness_l I hZF hω hSub he φ ρ η
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
    ⟨⟨D, hDH⟩, (hφ _).mpr hD⟩
  exact ⟨D'.val, D'.property, (hφ _).mp hD'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Decision

section _merged_1_Pull
/-! # 二步主条件在固定首阶段泛型中的稠密见证

对首坐标的每次加强应用二步主性，得到一张真实可定义的稠密原像。
原泛型遇到该原像，因而共同加强的首坐标仍被接受，不另换首阶段泛型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

theorem two_step_master_meet_l (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    (hT : Name_d M B T) {N v D r p s} (hm : Mstr_d M C S C N v)
    (hDN : M.mem D N) (hD : Dense_set_d M C S C D) (hr : Below_d M C S C r v)
    (hrp : KPair_d M r p s) (hp : U p) :
    ∃ x j a u, M.mem x D ∧ M.mem x N ∧ KPair_d M j a u ∧ U a ∧
      Below_d M C S C j r ∧ Entry_d M j x S := by
  let ρ : Env M 5 := ((((⟨fun _ => C, fun _ => C⟩ : Env M 1).push S).push N).push D).push r
  let φ : UnarySchema 5 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound 5))
      (.conj (.mem (.bound 2) (.bound 6))
      (.conj (below_m (.bound 8) (.bound 7) (.bound 8) (.bound 1) (.bound 4))
      (.conj (entry_m (.bound 1) (.bound 2) (.bound 7)) (kpair_m (.bound 1) (.bound 3) .newest))))))) }
  have hφ a : φ.denote ρ a ↔ ∃ x j u, M.mem x D ∧ M.mem x N ∧
      Below_d M C S C j r ∧ Entry_d M j x S ∧ KPair_d M j a u := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, below_sat_l M hZF.1, entry_sat_l M hZF.1, kpair_sat_l M hZF.1]
    rfl
  obtain_dep ⟨a, ha, x, j, u, hxD, hxN, hjr, hjx, hja⟩ := generic_pick_l hZF hU ⟨5, φ, ρ, hφ⟩ hp (by
    intro d hd
    obtain_dep ⟨y, hyd, hyr⟩ := two_step_lift_l O hZF h L hT hr.1 hrp hd
    obtain_dep ⟨x, hxD, hxN, j, hjy, hjx⟩ := hm.2.2 D hDN hD y (below_trans_l L hm.1 hyr hr)
    obtain_dep ⟨a, u, hja, _, _, _⟩ := (h.conditions j).mp hjy.1
    have had := ((two_step_le_l h hjy.1 hyr.1 hja hyd).mp hjy.2.2).1
    exact_pack ⟨a, had, x, j, u, hxD, hxN, below_trans_l L hr.1 hjy hyr, hjx, hja⟩)
  exact_pack ⟨x, j, a, u, hxD, hxN, hja, ha, hjr, hjx⟩

/-- 后阶段稠密集在每个首坐标被接受的二步条件以下均能实际命中。 -/
theorem two_step_hits_possible_l (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    {F x p s} (hx : M.mem x C) (hxp : KPair_d M x p s) (hp : U p)
    {Q V Y : (E).Domain} (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T V)
    (hF : Qval_d M B R z U F Y) (hY : Dense_set_d E Q V Q Y) :
    ∃ y, Below_d M C S C y x ∧ Step_hits_d M B R z F y := by
  have hsN : Name_d M B s := ⟨W, ((two_step_mem_l h hxp).mp hx).1, h.closed⟩
  obtain_dep ⟨a, hs⟩ := name_value_l (R := R) (z := z) (U := U) hsN
  let ρ := stage_env_l M A T F s
  let η := stage_env_l E Q V Y a
  let φ : Formula 1 4 := stage_dense_m (.bound 3) (.bound 2) (.bound 1) .newest
  have hφ : φ.FreeClosed := stage_dense_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have hρ : Env_val_d hZF ρ η := by
    intro t
    cases t with
    | free _ => exact hA
    | bound i => exact Fin.cases hs (Fin.cases hF (Fin.cases hT (fun _ => hA))) i
  have hd : Stage_dense_d E Q V Y a := by
    intro t ht
    have htne : t ≠ Q := fun he => KP.mem_irrefl_d (ZF.modelsKP (preserves_zf_l O hZF hU)) Q (he ▸ ht.1)
    obtain_dep ⟨u, hu, huY⟩ := hY.2 t ht.1 htne
    exact ⟨u, hu.1, hu.2.2, huY⟩
  obtain_dep ⟨c, hc, hforce⟩ := (forcing_truth_l O hZF hU φ hφ ρ η hρ).mpr
    ((stage_dense_sat_l E (extension_ext_l O hZF hU) η _ _ _ _).mpr hd)
  obtain_dep ⟨d, hdU, hdp, hdc⟩ := hU.directed p c hp hc
  have hd' := hU.proper d hdU
  obtain_dep ⟨y, hyd, hyx⟩ := two_step_lift_l O hZF h L (qval_name_l hT) hx hxp ⟨hd'.1, hd'.2, hdp⟩
  have hforce' := (forces_regular_l O hZF φ ρ (fun t => qval_name_l (hρ t))).1 c d (hU.proper c hc).1
    ⟨hd'.1, hd'.2, hdc⟩ hforce
  obtain_dep ⟨k, hky, hk⟩ := two_step_dense_l O hZF h L (qval_name_l hT) (qval_name_l hF)
    hx hyx.1 hxp hyd hyx.2.2 hforce' y (below_refl_l L hyx.1 hyx.2.1)
  exact ⟨k, below_trans_l L hx hky hyx, hk⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Pull
