import YesMetaZFC.SetTheory.Stationary.BadShellReflection
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 捕获后继的实际可数参数包

反射点、避免 club 及低层 Skolem 图由同一次真实构造给出，并装入一个内部有限集合。
对所有任务与保护集一次收集选择，后续大壳只需包含这张实际选择图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

section
variable (hKP : M.Models KP)

/-- 坐标依次为 κ,K,U,E,C,T,F,c,R,u,C₀,S₀,T₀,D₀,G。 -/
set_predicate Cp_data_d / cp_data_m (ω δ D a v:15) in M using I, hKP, hKP.1 :=
  ⟪v[0] ∈ δ ∧ KP.limit0_sat_l(v[0]) ∧ v_sat_l(v[0] , v[1]) ∧ a ∈ v[1] ∧
    Formula.satisfies_isPowerSet_iff(v[2] , v[1]) ∧ Sp_inter_d(D, v[1] , v[3]) ∧
    Bh_badset_d(ω, v[0] , v[1] , v[2] , v[3] , v[4]) ∧ Fseq_space_d(ω, v[2] , v[5]) ∧ Formula.satisfies_isFunctionFromTo_iff(v[6] , v[5] , v[2]) ∧
    (∀ Z ∈ v[4] , ¬ Fs_closed_d(ω, v[6] , Z)) ∧ Smem_d(v[7] , v[2] , v[8]) ∧
    ssk_sat_l(ω, v[7] , v[2] , v[9] , v[10] , v[11] , v[12] , v[13] , v[14])⟫

end

@[simp] theorem cp_data_closed_l {n} (ω δ D a : Term n) (v : Fin 15 → Term n)
    (hw : ω.freeSupport = []) (hδ : δ.freeSupport = []) (hd : D.freeSupport = []) (ha : a.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) : (cp_data_m (𝒞 := 𝒞) ω δ D a v).FreeClosed := by
  simp -implicitDefEqProofs [cp_data_m,Definitional.Formula.FreeClosed,hw,hδ,hd,ha,hv]

section
variable (hKP : M.Models KP)

set_predicate Cp_reply_d / cp_reply_m (ω δ D a r) in M using I, hKP, hKP.1 :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(r, ω) ∧ ∃ v : 15,
    (⋀ᶠ i : 15, v[i] ∈ r) ∧ Cp_data_d(ω, δ, D, a, v)⟫

end

omit I in
/-- 从原 Woodin 反射和实际 Skolem 选择构造参数包。 -/
theorem cp_reply_exists_l (hZFC : M.Models ZFC) {ω δ V D a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V) (ha : M.mem a V)
    (predense : Ct_predense_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V D) :
    ∃ r, Cp_reply_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω δ D a r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨κ,K,U,E,C,T,F,hκ,measurable,rankK,haK,power,inter,bad,space,fn,avoid,_⟩ :=
    bh_woodin_reflect_l hZFC hω hd rank ha predense
  obtain ⟨c,R,model,relation⟩ := smdl_membership_l J Z ⟨K,(power K).mpr (fun _ h => h)⟩
  obtain ⟨u,C₀,S₀,T₀,D₀,G,skolem⟩ := ssk_exists_l J hZFC hω c model.2.1
  let v : Fin 15 → M.Domain := Fin.cases κ (Fin.cases K (Fin.cases U (Fin.cases E (Fin.cases C
    (Fin.cases T (Fin.cases F (Fin.cases c (Fin.cases R (Fin.cases u (Fin.cases C₀
      (Fin.cases S₀ (Fin.cases T₀ (Fin.cases D₀ (fun _ => G))))))))))))))
  obtain ⟨r,finite,read⟩ := ZF.finite_params_l J Z hω v
  exact ⟨r,ZF.finite_countable_l J Z hω finite,v,fun i => (read (v i)).mpr ⟨i,rfl⟩,
    hκ,(measurable.regular_l J Z).isLimitOrdinal,rankK,haK,power,inter,bad,space,fn,avoid,
    ⟨model,relation⟩,skolem⟩

omit I in
/-- 一张实际图同时为所有预稠密子集与保护集选取参数包。 -/
theorem cp_selector_exists_l (hZFC : M.Models ZFC) {ω δ V : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V) :
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
    ∃ A B F, M.IsSetFunctionFromTo J F A B ∧
      (∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d J ω V D → KPair_d M p D a → M.mem p A) ∧
      ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d J ω δ D a r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z V
  obtain ⟨Q,product⟩ := ZF.exists_cartesianProduct Z J P V
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => ω),fun _ => V⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (ct_predense_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 1)))) }
  have test p : φ.denote ρ p ↔ ∃ D a, KPair_d M p D a ∧ Ct_predense_d J ω V D := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,ct_predense_sat_l J Z.1]; rfl
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ Q
  have member p : M.mem p A ↔ ∃ D a, M.MemberSubset D V ∧ M.mem a V ∧
      KPair_d M p D a ∧ Ct_predense_d J ω V D := by
    constructor
    · intro hp
      obtain ⟨D,hD,a,ha,pair⟩ := (product p).mp ((sep p).mp hp).1
      obtain ⟨D',a',pair',dense⟩ := (test p).mp ((sep p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨D,a,(power D).mp hD,ha,pair,dense⟩
    · rintro ⟨D,a,hD,ha,pair,dense⟩
      exact (sep p).mpr ⟨(product p).mpr ⟨D,(power D).mpr hD,a,ha,pair⟩,(test p).mpr ⟨D,a,pair,dense⟩⟩
  let η : Env M 2 := ⟨Fin.cases δ (fun _ => ω),fun _ => δ⟩
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
    (cp_reply_m (𝒞 := kpair_convention_l) (.bound 5) (.bound 4) (.bound 1) .newest (.bound 2)))) }
  have reply p r : ψ.denote η p r ↔ ∃ D a, KPair_d M p D a ∧ Cp_reply_d J ω δ D a r := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,cp_reply_sat_l J (ZF.modelsKP Z)]; rfl
  obtain ⟨B,F,fn,select⟩ := ZFC.collect_choice_l J hZFC ψ η A (fun p hp => by
    obtain ⟨D,a,_,ha,pair,dense⟩ := (member p).mp hp
    obtain ⟨r,hr⟩ := cp_reply_exists_l hZFC hω hd rank ha dense
    exact ⟨r,(reply p r).mpr ⟨D,a,pair,hr⟩⟩)
  refine ⟨A,B,F,fn,fun D a p hD ha dense pair => (member p).mpr ⟨D,a,hD,ha,pair,dense⟩,?_⟩
  intro D a p r pair edge
  obtain ⟨D',a',pair',result⟩ := (reply p r).mp (select p r edge)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact result

end YesMetaZFC.SetTheory.Stationary
