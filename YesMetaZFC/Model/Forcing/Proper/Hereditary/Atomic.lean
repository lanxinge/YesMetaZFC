import YesMetaZFC.Model.Forcing.Proper.Hereditary.NameBound
import YesMetaZFC.Model.Forcing.Atomic.Equivalence
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.Model.Forcing.Reflection.Transitive
import YesMetaZFC.Model.Forcing.Atomic.Truth

section _merged_0_AtomicWitness
/-! # H(χ) 中的名称支撑与等号力迫证书

把已有闭支撑限制到端点的传递闭包，得到遗传小支撑。其上的双模拟图是三个
遗传小集合之积的子集，因此等号力迫的证书也确实属于 H(χ)。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H : M.Domain} (hω : M.IsOmega ω)
  (lim : M.IsLimitOrdinal χ) (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
include hω lim hωχ hH

/-- 遗传小名称可取共同的遗传小闭支撑。 -/
theorem h_support_l {B s t} (hs : Name_d M B s) (ht : Name_d M B t) (hsH : M.mem s H) (htH : M.mem t H) :
    ∃ S, M.mem s S ∧ M.mem t S ∧ Supp_d M B S ∧ M.mem S H := by
  obtain_dep ⟨A, hsA, htA, hA⟩ := name_support_l M (KP.exists_pair (ZF.modelsKP hZF)) (KP.exists_union (ZF.modelsKP hZF)) hs ht
  obtain_dep ⟨T,α,hT,αχ,f,hf⟩ := (hH s).mp hsH
  obtain_dep ⟨U,β,hU,βχ,g,hg⟩ := (hH t).mp htH
  obtain_dep ⟨ν,νχ,inf,⟨j,hj⟩,⟨k,hk⟩⟩ := ZF.common_cardinal_l I hZF lim.1 hωχ αχ βχ
  obtain_dep ⟨W,hu⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) T U
  have trW : M.TransitiveSet W := fun x hx y hy => (hu y).mpr (((hu x).mp hx).elim
    (fun xt => .inl (hT.1 x xt y hy)) (fun xu => .inr (hU.1 x xu y hy)))
  have size := ZF.infinite_union_two_l I hZF hω inf (ZF.exists_compositionInjection hZF I hf hj)
    (ZF.exists_compositionInjection hZF I hg hk) hu
  obtain_dep ⟨S, hS⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) A W
  refine ⟨S, (hS s).mpr ⟨hsA,(hu s).mpr (.inl hT.2.1)⟩,
    (hS t).mpr ⟨htA,(hu t).mpr (.inr hU.2.1)⟩, ?_,
    (hH S).mpr (ZF.hmem_of_subset_l I hZF lim trW (fun a ha => ((hS a).mp ha).2) νχ size)⟩
  intro u hu p hp
  obtain_dep ⟨huA, huT⟩ := (hS u).mp hu
  obtain_dep ⟨a, b, hpa, haA, hb⟩ := hA u huA p hp
  obtain_dep ⟨v, hvp, hav⟩ := (kpair_union_l M hpa a).mpr (Or.inl rfl)
  exact ⟨a, b, hpa, (hS a).mpr ⟨haA, trW v (trW p (trW u huT p hp) v hvp) a hav⟩, hb⟩

/-- 有界三元关系只占据 B×(S×S)；这是其遗传小性的精确集合界。 -/
theorem h_triple_relation_l {B S F} (hB : M.mem B H) (hS : M.mem S H)
    (hF : ∀ v, M.mem v F → ∃ p s t, M.mem p B ∧ M.mem s S ∧ M.mem t S ∧ Triple_d M v p s t) : M.mem F H := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I S S
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_cartesianProduct hZF I B P
  apply ZF.h_subsets_l I hZF lim hH
    (ZF.h_product_limit_l hZF hω lim hωχ hH hB (ZF.h_product_limit_l hZF hω lim hωχ hH hS hS hP) hQ) F
  intro v hv
  obtain_dep ⟨p, s, t, hp, hs, ht, a, ha, hv⟩ := hF v hv
  exact (hQ v).mpr ⟨p, hp, a, (hP a).mpr ⟨s, hs, t, ht, ha⟩, hv⟩

/-- 等号力迫的双模拟证书可取在 H(χ) 中。 -/
theorem h_eq_witness_l {B R z p s t} (hB : M.mem B H) (hs : Name_d M B s) (ht : Name_d M B t)
    (hsH : M.mem s H) (htH : M.mem t H) (h : Eq_force_d M B R z p s t) :
    ∃ F, M.mem F H ∧ Bisim_d M B R z F ∧ Rel_d M F p s t := by
  obtain_dep ⟨S, hsS, htS, hS, hSH⟩ := h_support_l hZFC hω lim hωχ hH hs ht hsH htH
  let ρ : Env M 3 := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z
  let φ : BinarySchema 4 := { code := closedₛ eq_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨F, hBound, hF⟩ := rel_separation_bound_l hZF φ ρ B S
  have hf p s t : Rel_d M F p s t ↔ M.mem p B ∧ M.mem s S ∧ M.mem t S ∧ Eq_force_d M B R z p s t := by
    simpa only [schema_eval, φ, eq_force_sat_l M hZF.1] using! hF p s t
  refine ⟨F, h_triple_relation_l hZFC hω lim hωχ hH hB hSH hBound, ?_,
    (hf p s t).mpr ⟨h.1, hsS, htS, h⟩⟩
  intro q a b hab
  obtain_dep ⟨_, ha, hb, hab⟩ := (hf q a b).mp hab
  obtain_dep ⟨_, hl, hr⟩ := (eq_force_unfold_l M hZF ⟨S, ha, hS⟩ ⟨S, hb, hS⟩).mp hab
  constructor
  · intro v d hv r hq hrd
    obtain_dep ⟨u, w, e, hur, hw, hue, hvw⟩ := hl v d hv r hq hrd
    exact_pack ⟨u, w, e, hur, hw, hue, (hf u v w).mpr
      ⟨hur.1, (supp_entry_l M hS ha hv).1, (supp_entry_l M hS hb hw).1, hvw⟩⟩
  · intro v d hv r hq hrd
    obtain_dep ⟨u, w, e, hur, hw, hue, hwv⟩ := hr v d hv r hq hrd
    exact_pack ⟨u, w, e, hur, hw, hue, (hf u w v).mpr
      ⟨hur.1, (supp_entry_l M hS ha hw).1, (supp_entry_l M hS hb hv).1, hwv⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_AtomicWitness

section _merged_1_Atomic
/-! # H(χ) 中名称与原子力迫的绝对性

反向解释的存在见证由遗传小支撑与双模拟定理实际给出；其余量词由传递性覆盖。
因此内部初等性可直接消费原子的力迫公式，不必假设 H(χ) 满足幂集公理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H c T : M.Domain} (hω : M.IsOmega ω)
  (hχ : M.IsLimitOrdinal χ) (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
  (hM : Smdl_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c H T)
  (hT : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
local_alias "L" => smdl_structure_l I (R := T) (And.left (And.right hM))
local_alias "htr" => ZF.h_transitive_l I hZF hH
include hω hχ hωχ hH hT

theorem smem_name_l (B t : (L).Domain) : Name_d L B t ↔ Name_d M B.val t.val := by
  constructor
  · rintro ⟨S, ht, hS⟩
    exact ⟨S.val, (smem_member_l I hM hT t S).mp ht, (smem_supp_l I hM hT htr B S).mp hS⟩
  · intro ht
    obtain_dep ⟨S, htS, _, hS, hSH⟩ := h_support_l hZFC hω hχ hωχ hH ht ht t.property t.property
    let S' : (L).Domain := ⟨S, hSH⟩
    exact ⟨S', (smem_member_l I hM hT t S').mpr htS, (smem_supp_l I hM hT htr B S').mpr hS⟩

theorem smem_eq_force_l (B R z p s t : (L).Domain) (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) :
    Eq_force_d L B R z p s t ↔ Eq_force_d M B.val R.val z.val p.val s.val t.val := by
  constructor
  · rintro ⟨hp, F, hF, hst⟩
    exact ⟨(smem_member_l I hM hT p B).mp hp, F.val, (smem_bisim_l I hM hT htr B R z F).mp hF,
      (smem_rel_l I hM hT htr F p s t).mp hst⟩
  · intro h
    obtain_dep ⟨F, hFH, hF, hst⟩ := h_eq_witness_l hZFC hω hχ hωχ hH B.property hs ht s.property t.property h
    let F' : (L).Domain := ⟨F, hFH⟩
    exact ⟨(smem_member_l I hM hT p B).mpr h.1, F', (smem_bisim_l I hM hT htr B R z F').mpr hF,
      (smem_rel_l I hM hT htr F' p s t).mpr hst⟩

theorem smem_mem_force_l (B R z p s t : (L).Domain) (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) :
    Mem_force_d L B R z p s t ↔ Mem_force_d M B.val R.val z.val p.val s.val t.val := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨(smem_member_l I hM hT p B).mp hp, fun q hq => ?_⟩
    let q' : (L).Domain := ⟨q, htr B.val B.property q hq.1⟩
    obtain_dep ⟨r, a, b, hr, hab, hrb, he⟩ := h q' ((smem_below_l I hM hT htr B R z q' p).mpr hq)
    have hab' := (smem_entry_l I hM hT htr a b t).mp hab
    exact_pack ⟨r.val, a.val, b.val, (smem_below_l I hM hT htr B R z r q').mp hr, hab',
      (smem_entry_l I hM hT htr r b R).mp hrb,
      (smem_eq_force_l hZFC hω hχ hωχ hH hM hT B R z r s a hs (name_entry_l M ht hab').1).mp he⟩
  · rintro ⟨hp, h⟩
    refine ⟨(smem_member_l I hM hT p B).mpr hp, fun q hq => ?_⟩
    obtain_dep ⟨r, a, b, hr, hab, hrb, he⟩ := h q.val ((smem_below_l I hM hT htr B R z q p).mp hq)
    let r' : (L).Domain := ⟨r, htr B.val B.property r hr.1⟩
    let a' : (L).Domain := ⟨a, (trans_entry_l htr t.property hab).1⟩
    let b' : (L).Domain := ⟨b, (trans_entry_l htr t.property hab).2⟩
    exact_pack ⟨r', a', b', (smem_below_l I hM hT htr B R z r' q).mpr hr,
      (smem_entry_l I hM hT htr a' b' t).mpr hab, (smem_entry_l I hM hT htr r' b' R).mpr hrb,
      (smem_eq_force_l hZFC hω hχ hωχ hH hM hT B R z r' s a' hs (name_entry_l M ht hab).1).mpr he⟩

theorem smem_wit_l (B R z p s t : (L).Domain) (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) :
    Wit_d L false B R z p s t ↔ Wit_d M false B.val R.val z.val p.val s.val t.val := by
  constructor
  · rintro ⟨a, b, hab, hpb, he⟩
    have hab' := (smem_entry_l I hM hT htr a b t).mp hab
    exact ⟨a.val, b.val, hab', (smem_entry_l I hM hT htr p b R).mp hpb,
      (smem_eq_force_l hZFC hω hχ hωχ hH hM hT B R z p s a hs (name_entry_l M ht hab').1).mp he⟩
  · rintro ⟨a, b, hab, hpb, he⟩
    let a' : (L).Domain := ⟨a, (trans_entry_l htr t.property hab).1⟩
    let b' : (L).Domain := ⟨b, (trans_entry_l htr t.property hab).2⟩
    exact ⟨a', b', (smem_entry_l I hM hT htr a' b' t).mpr hab, (smem_entry_l I hM hT htr p b' R).mpr hpb,
      (smem_eq_force_l hZFC hω hχ hωχ hH hM hT B R z p s a' hs (name_entry_l M ht hab).1).mpr he⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Atomic
