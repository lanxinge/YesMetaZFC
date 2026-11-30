import YesMetaZFC.SetTheory.Stationary.CaptureSeed
import YesMetaZFC.SetTheory.Stationary.CountableRestriction

/-! # SH14 条件下真实低塔限制的泛型性

把某个条件下的相对稠密集补成全塔预稠密集：其余部分恰为与该条件不相容的条件。
SH14 种子回收命中补集，而真实低塔共同加强排除不相容分支。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 相对稠密集在不相容锥上补全为实际预稠密集，保留全部低条件。 -/
theorem ct_relative_predense_l (hZF : M.Models ZF) {ω V Q S p D : M.Domain}
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (hp : M.mem p Q) (dense : Dense_d M Q S Q (fun q => M.mem q D) p) :
    ∃ A, Ct_predense_d I ω V A ∧
      ∀ q, M.mem q A ↔ M.mem q Q ∧ (M.mem q D ∨ ¬ Ct_compatible_d I ω V p q) := by
  classical
  let φ : UnarySchema 4 := { code := closedₛ (.disj (.mem .newest (.bound 4))
    (.neg (ct_compatible_m (𝒞 := 𝒞) (.bound 1) (.bound 2) (.bound 3) .newest))) }
  let ρ : Env M 4 := ⟨fun i => [ω,V,p,D].get i,fun _ => p⟩
  obtain ⟨A,sep⟩ := ZF.separation_exists_d hZF φ ρ Q
  have read q : M.mem q A ↔ M.mem q Q ∧ (M.mem q D ∨ ¬ Ct_compatible_d I ω V p q) := by
    refine (sep q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,ct_compatible_sat_l I hZF.1]
    rfl
  refine ⟨A,fun q hq => ?_,read⟩
  have hqQ := (carrier q).mpr hq
  by_cases compat : Ct_compatible_d I ω V p q
  · obtain ⟨c,hc,cp,cq⟩ := compat
    have hcQ := (carrier c).mpr hc
    obtain ⟨d,hd,hdD⟩ := dense c ⟨hcQ,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) Q (eq ▸ hcQ),
      (order c p).mpr ⟨hcQ,hp,cp⟩⟩
    have dc := ((order d c).mp hd.2.2).2.2
    have condition := (carrier d).mp hd.1
    obtain ⟨_,X,_,union,_⟩ := condition.1
    exact ⟨d,(read d).mpr ⟨hd.1,Or.inl hdD⟩,condition,d,condition,
      ft_le_trans_l hZF.1 dc cq,ft_le_refl_l union⟩
  · obtain ⟨_,X,_,union,_⟩ := hq.1
    exact ⟨q,(read q).mpr ⟨hqQ,Or.inr compat⟩,hq,q,hq,ft_le_refl_l union,ft_le_refl_l union⟩

omit I in
/-- 原全塔泛型含 SH14 条件时，其实际低塔限制满足完整相对泛型判据。 -/
theorem sh14_restriction_generic_l (hZFC : M.Models ZFC)
    {ω m W P R a U K η i δ V Q S : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m W)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G) (ga : G a) (union : M.IsUnionOf U a)
    (members : ∀ X, M.mem X a → Sh14_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η U X)
    (power : M.IsPowerSetOf U K) (edge : Rd_entry_d i δ η) (limit : M.IsLimitOrdinal δ)
    (low : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (sub : M.MemberSubset V K) (above : M.MemberSubset V W)
    (small : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q)
    (read : ∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M := M) p q) :
    Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  have lowU : M.MemberSubset V U := fun b hb => (power b).mpr (fun x hx => sub x (v_transitive_l J low b hb x hx))
  have hit {D} (valid : M.MemberSubset D Q) (dense : Ct_predense_d J ω V D) : ∃ b, M.mem b D ∧ G b :=
    sh14_predense_hit_l hZFC hω rank carrier order generic ga union members edge low lowU
      ((power D).mpr (fun b hb => sub b ((small b).mp (valid b hb)).1.1))
      (fun b hb => (small b).mp (valid b hb)) above dense
  refine ⟨(fun p hp => ⟨hp.1,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hp.1)⟩),?_,?_,?_,?_⟩
  · obtain ⟨p,hp,gp⟩ := hit (fun _ h => h) (ct_predense_carrier_l J small)
    exact ⟨p,hp,gp⟩
  · intro p q hp hq pq
    have pP := small.full_subset_l J carrier above p hp.1
    have qP := small.full_subset_l J carrier above q hq
    exact ⟨hq,generic.upward p q hp.2 qP ((order p q).mpr ⟨pP,qP,((read p q).mp pq).2.2⟩)⟩
  · intro p q hp hq
    obtain ⟨r,hr,gr,rp,rq⟩ := ct_restriction_common_l Z hω limit low small carrier above order generic hp.1 hq.1 hp.2 hq.2
    exact ⟨r,⟨hr,gr⟩,(read r p).mpr ⟨hr,hp.1,rp⟩,(read r q).mpr ⟨hr,hq.1,rq⟩⟩
  · intro p hp D dense
    obtain ⟨A,predense,member⟩ := ct_relative_predense_l J Z small read hp.1 dense
    obtain ⟨q,hqA,gq⟩ := hit (fun q hq => ((member q).mp hq).1) predense
    obtain ⟨hq,hd|incompatible⟩ := (member q).mp hqA
    · exact ⟨q,⟨hq,gq⟩,hd⟩
    · obtain ⟨r,hr,_,rp,rq⟩ := ct_restriction_common_l Z hω limit low small carrier above order generic hp.1 hq hp.2 gq
      exact (incompatible ⟨r,(small r).mp hr,rp,rq⟩).elim

end YesMetaZFC.SetTheory.Stationary
