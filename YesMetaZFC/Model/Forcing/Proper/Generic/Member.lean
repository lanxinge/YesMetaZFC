import YesMetaZFC.Model.Forcing.Proper.Hereditary.Atomic
import YesMetaZFC.Model.Forcing.Proper.Elementary.Countable
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_AtomicDecision
/-! # 初等模型内的原子成员判定集

判定“当前条件已有带权成员见证，或其后永远没有见证”。判定集是 B 的真实
子集，因而属于 H(χ)；原子绝对性使内部初等性将同一个精确判定集取到 N 中。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate At_dec_d[M] / at_dec_m (B R z s t D) in M :=
  ⟪D ⊆ B ∧ (∀ p ∈ B, p ∈ D ↔ ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) ∧
    (wit_sat_l[false] (B, R, z, p, s, t) ∨ (∀ x, below_sat_l(B, R, z, x, p) →
    ¬ wit_sat_l[false] (B, R, z, x, s, t))))⟫


theorem at_dec_exists_l (hZF : M.Models ZF) (B R z s t : M.Domain) : ∃ D, At_dec_d M B R z s t D := by
  let ρ : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push s).push t
  let φ : UnarySchema 5 := {
    code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 3)))
      (.disj (wit_m false (.bound 5) (.bound 4) (.bound 3) .newest (.bound 2) (.bound 1))
        (.forallE (.imp (below_m (.bound 6) (.bound 5) (.bound 4) .newest (.bound 1))
          (.neg (wit_m false (.bound 6) (.bound 5) (.bound 4) .newest (.bound 3) (.bound 2)))))) }
  have hφ p : φ.denote ρ p ↔ p ≠ z ∧
      (Wit_d M false B R z p s t ∨ Neg_d M B R z (fun q => Wit_d M false B R z q s t) p) := by
    simp only [schema_eval, φ, Neg_d, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_disj_iff, wit_sat_l M hZF.1,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, below_sat_l M hZF.1]
    rfl
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ B
  refine ⟨D, (fun p hp => ((hD p).mp hp).1), fun p hp => ?_⟩
  exact (hD p).trans ((and_iff_right hp).trans (hφ p))

theorem at_dec_dense_l {B R z s t D} (O : Cond_order_d M B R z) (hD : At_dec_d M B R z s t D) :
    Dense_set_d M B R z D := by
  classical
  refine ⟨fun p hp => ⟨hD.1 p hp, ((hD.2 p (hD.1 p hp)).mp hp).1⟩, fun p hp hz => ?_⟩
  by_cases h : ∃ q, Below_d M B R z q p ∧ Wit_d M false B R z q s t
  · obtain_dep ⟨q, hq, hw⟩ := h
    exact ⟨q, hq, (hD.2 q hq.1).mpr ⟨hq.2.1, Or.inl hw⟩⟩
  · exact ⟨p, below_refl_l O hp hz, (hD.2 p hp).mpr ⟨hz, Or.inr (fun q hq hw => h ⟨q, hq, hw⟩)⟩⟩

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H c T : M.Domain} (hω : M.IsOmega ω)
  (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ) (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
  (hM : Smdl_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c H T)
  (hT : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
local_alias "L" => smdl_structure_l I (R := T) (And.left (And.right hM))
local_alias "htr" => ZF.h_transitive_l I hZF hH
include hω hχ hωχ hH hT

theorem smem_at_dec_l (B R z s t D : (L).Domain) (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) :
    At_dec_d L B R z s t D ↔ At_dec_d M B.val R.val z.val s.val t.val D.val := by
  have hw p : Wit_d L false B R z p s t ↔ Wit_d M false B.val R.val z.val p.val s.val t.val :=
    smem_wit_l hZFC hω hχ.isLimitOrdinal hωχ hH hM hT B R z p s t hs ht
  have hn p : Neg_d L B R z (fun q => Wit_d L false B R z q s t) p ↔
      Neg_d M B.val R.val z.val (fun q => Wit_d M false B.val R.val z.val q s.val t.val) p.val := by
    constructor
    · intro h q hq hqw
      let q' : (L).Domain := ⟨q, htr B.val B.property q hq.1⟩
      exact h q' ((smem_below_l I hM hT htr B R z q' p).mpr hq) ((hw q').mpr hqw)
    · exact fun h q hq hwq => h q.val ((smem_below_l I hM hT htr B R z q p).mp hq) ((hw q).mp hwq)
  have hc p : (p ≠ z ∧ (Wit_d L false B R z p s t ∨ Neg_d L B R z (fun q => Wit_d L false B R z q s t) p)) ↔
      p.val ≠ z.val ∧ (Wit_d M false B.val R.val z.val p.val s.val t.val ∨
        Neg_d M B.val R.val z.val (fun q => Wit_d M false B.val R.val z.val q s.val t.val) p.val) :=
    and_congr (not_congr ⟨congrArg Subtype.val, Subtype.ext⟩) (or_congr (hw p) (hn p))
  constructor
  · rintro ⟨hD, h⟩
    refine ⟨(smem_subset_l I hM hT htr D B).mp hD, fun p hp => ?_⟩
    let p' : (L).Domain := ⟨p, htr B.val B.property p hp⟩
    exact (smem_member_l I hM hT p' D).symm.trans
      ((h p' ((smem_member_l I hM hT p' B).mpr hp)).trans (hc p'))
  · rintro ⟨hD, h⟩
    exact ⟨(smem_subset_l I hM hT htr D B).mpr hD, fun p hp => (smem_member_l I hM hT p D).trans
      ((h p.val ((smem_member_l I hM hT p B).mp hp)).trans (hc p).symm)⟩

omit hM in
theorem selem_at_dec_l {d N S B R z s t} (hS : Ssub_d I c d H T N S) (he : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hsN : M.mem s N) (htN : M.mem t N)
    (hs : Name_d M B s) (ht : Name_d M B t) : ∃ D, M.mem D N ∧ At_dec_d M B R z s t D := by
  let A := smdl_structure_l I (R := T) hS.source.2.1
  let K := smdl_structure_l I (R := S) hS.target.2.1
  let ρ : Env A 5 := ((((⟨fun _ => ⟨B, hS.subset B hB⟩, fun _ => ⟨B, hS.subset B hB⟩⟩ : Env A 1).push
    ⟨R, hS.subset R hR⟩).push ⟨z, hS.subset z hz⟩).push ⟨s, hS.subset s hsN⟩).push ⟨t, hS.subset t htN⟩
  let η : Env K 5 := ((((⟨fun _ => ⟨B, hB⟩, fun _ => ⟨B, hB⟩⟩ : Env K 1).push ⟨R, hR⟩).push
    ⟨z, hz⟩).push ⟨s, hsN⟩).push ⟨t, htN⟩
  let φ : UnarySchema 5 := { code := closedₛ at_dec_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ (D : A.Domain) : φ.denote ρ D ↔ At_dec_d M B R z s t D.val := by
    apply (UnarySchema.read_open _ _ ρ D).trans
    exact (at_dec_sat_l (smem_ext_l I hS.source hT htr hZF.1) _ _ _ _ _ _ _).trans
      (smem_at_dec_l hZFC hω hχ hωχ hH hS.source hT _ _ _ _ _ D hs ht)
  obtain_dep ⟨D, hD⟩ := at_dec_exists_l hZF B R z s t
  have hDH := ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH (hS.subset B hB) D hD.1
  obtain_dep ⟨D', hD'⟩ := selem_witness_l I hZF hω hS he φ ρ η
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
    ⟨⟨D, hDH⟩, (hφ _).mpr hD⟩
  exact ⟨D'.val, D'.property, (hφ _).mp hD'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_AtomicDecision

section _merged_1_Member
/-! # 主条件下的 N 内名称成员见证

N 中的两个名称若在泛型中满足隶属，主条件先在 N 中遇到原子判定集；
其否定分支不可能发生。初等性再把带权子名称和权重同时取回 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H c T : M.Domain} (hω : M.IsOmega ω)
  (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ) (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
  (hT : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
local_alias "htr" => ZF.h_transitive_l I hZF hH
include hω hχ hωχ hH hT

theorem selem_wit_pick_l {d N S B R z p s t} (hS : Ssub_d I c d H T N S) (he : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hp : M.mem p N)
    (hsN : M.mem s N) (htN : M.mem t N) (hs : Name_d M B s) (ht : Name_d M B t)
    (hw : Wit_d M false B R z p s t) : ∃ a b, M.mem a N ∧ M.mem b N ∧ Entry_d M a b t ∧
      Entry_d M p b R ∧ Eq_force_d M B R z p s a := by
  let A := smdl_structure_l I (R := T) hS.source.2.1
  let K := smdl_structure_l I (R := S) hS.target.2.1
  let ρ : Env A 6 := (((((⟨fun _ => ⟨B, hS.subset B hB⟩, fun _ => ⟨B, hS.subset B hB⟩⟩ : Env A 1).push
    ⟨R, hS.subset R hR⟩).push ⟨z, hS.subset z hz⟩).push ⟨s, hS.subset s hsN⟩).push
    ⟨t, hS.subset t htN⟩).push ⟨p, hS.subset p hp⟩
  let η : Env K 6 := (((((⟨fun _ => ⟨B, hB⟩, fun _ => ⟨B, hB⟩⟩ : Env K 1).push ⟨R, hR⟩).push
    ⟨z, hz⟩).push ⟨s, hsN⟩).push ⟨t, htN⟩).push ⟨p, hp⟩
  let θ : BinarySchema 6 := {
    code := closedₛ .conj (entry_m (.bound 1) .newest (.bound 3))
      (.conj (entry_m (.bound 2) .newest (.bound 6))
        (eq_force_m (.bound 7) (.bound 6) (.bound 5) (.bound 2) (.bound 4) (.bound 1))) }
  have hθ (a b : A.Domain) : θ.denote ρ a b ↔ Entry_d M a.val b.val t ∧
      Entry_d M p b.val R ∧ Eq_force_d M B R z p s a.val := by
    simp only [schema_eval, θ, Formula.satisfies_conj_iff,
      entry_sat_l A (smem_ext_l I hS.source hT htr hZF.1), eq_force_sat_l A (smem_ext_l I hS.source hT htr hZF.1)]
    change (Entry_d A a b (ρ.bound 1) ∧ Entry_d A (ρ.bound 0) b (ρ.bound 4) ∧
      Eq_force_d A (ρ.bound 5) (ρ.bound 4) (ρ.bound 3) (ρ.bound 0) (ρ.bound 2) a) ↔ _
    rw [smem_entry_l I hS.source hT htr a b (ρ.bound 1), smem_entry_l I hS.source hT htr (ρ.bound 0) b (ρ.bound 4)]
    exact and_congr_right fun hab => and_congr Iff.rfl
      (smem_eq_force_l hZFC hω hχ.isLimitOrdinal hωχ hH hS.source hT _ _ _ _ _ a hs (name_entry_l M ht hab).1)
  obtain_dep ⟨a, b, hab, hpb, hea⟩ := hw
  let a' : A.Domain := ⟨a, (trans_entry_l htr (hS.subset t htN) hab).1⟩
  let b' : A.Domain := ⟨b, (trans_entry_l htr (hS.subset t htN) hab).2⟩
  have hρη : ∀ i, (ρ.bound i).val = (η.bound i).val :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨aN, bN, habN⟩ := selem_binary_witness_l I hZF hω hS he θ ρ η hρη
    ⟨a', b', (hθ a' b').mpr ⟨hab, hpb, hea⟩⟩
  exact ⟨aN.val, bN.val, aN.property, bN.property, (hθ _ _).mp habN⟩

/-- 泛型中的隶属可由 N 内的实际带权条目见证，且权重仍被泛型接受。 -/
theorem ng_member_pick_l {d N S B R z q s t} (O : Cond_order_d M B R z) {U}
    (hU : Generic_d M B R z U) (hS : Ssub_d I c d H T N S) (he : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hsN : M.mem s N) (htN : M.mem t N)
    (hm : Mstr_d M B R z N q) (hq : U q)
    {x y : (extension_l M hZF B R z U).Domain} (hs : Qval_d M B R z U s x) (ht : Qval_d M B R z U t y)
    (hxy : x ∈ y) : ∃ a b, M.mem a N ∧ M.mem b N ∧ Entry_d M a b t ∧ U b ∧ Qval_d M B R z U a x := by
  obtain_dep ⟨D, hDN, hD⟩ := selem_at_dec_l hZFC hω hχ hωχ hH hT hS he hB hR hz hsN htN (qval_name_l hs) (qval_name_l ht)
  obtain_dep ⟨p, hpN, hpD, hpU⟩ := mstr_generic_l hZF hU hq hm hDN (at_dec_dense_l O hD)
  have hp := hU.proper p hpU
  have hw : Wit_d M false B R z p s t := by
    rcases ((hD.2 p hp.1).mp hpD).2 with hw | hn
    · exact hw
    · obtain_dep ⟨v, hvU, hv⟩ := (qval_mem_forcing_l O hZF hU hs ht).mpr hxy
      obtain_dep ⟨r, hrU, hrp, hrv⟩ := hU.directed p v hpU hvU
      have hr := hU.proper r hrU
      obtain_dep ⟨w, a, b, hwr, hab, hwb, he⟩ := hv.2 r ⟨hr.1, hr.2, hrv⟩
      exact (hn w (below_trans_l O hp.1 hwr ⟨hr.1, hr.2, hrp⟩) ⟨a, b, hab, hwb, he⟩).elim
  obtain_dep ⟨a, b, haN, hbN, hab, hpb, heq⟩ := selem_wit_pick_l hZFC hω hχ hωχ hH hT
    hS he hB hR hz hpN hsN htN (qval_name_l hs) (qval_name_l ht) hw
  have ha := (name_entry_l M (qval_name_l ht) hab).1
  obtain_dep ⟨v, hav⟩ := name_value_l (R := R) (z := z) (U := U) ha
  have hvx := (qval_eq_l O hZF hU hs hav).mp ⟨p, hpU, heq⟩
  exact_pack ⟨a, b, haN, hbN, hab, hU.upward p b hpU (name_entry_l M (qval_name_l ht) hab).2 hpb, hvx.symm ▸ hav⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Member
